"""
Independent check of the linearised edge problem (Kantenmoden-Papierrechnung.md).

Idea: build omega = omega0 + eps*omega1 with a claimed eigenmode omega1 and test the
NONLINEAR conditions directly on the two sides of the sheet:
  (i)  the two images of the real w-axis, zeta(phi>0) and zeta(phi<0), are the same curve;
  (ii) at coinciding points  q_plus^2 - q_minus^2 = lambda^2.
For a true eigenmode both residuals must scale like eps^2; for anything else like eps.
No use is made of the linearised welding formula: the partner point is found as the
closest point on the other curve.
"""
import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize_scalar

pi = np.pi
g = np.exp(2*pi)
lam2 = 1.0 - np.exp(-2*pi)          # V = 1

def F(k):
    return (1+k)*((1+g)*np.cos(pi*k) - np.exp(-pi*k) - g*np.exp(pi*k)) - (g-1)*np.sin(pi*k)

def eigvec(kappa):
    u = np.exp(pi*kappa*(1j-1)); v = np.exp(-pi*kappa*(1+1j))
    A = (v-g); C = -(u-g)            # from  A(u-g) + C(v-g) = 0
    n = max(abs(A), abs(C))
    return A/n, C/n

def residuals(kappa, A, C, eps, tmin=-34.0, tmax=0.0, N=680001):
    t = np.linspace(tmin, tmax, N); h = t[1]-t[0]
    B = np.conj(C)
    def omega(tau):                  # tau = log w
        return 1j*tau + eps*(A*np.exp(kappa*tau) + B*np.exp(np.conj(kappa)*tau))
    # bottom line: w = e^t ; top line: w = -e^t = e^{t + i pi}
    ob = omega(t + 0j); ot = omega(t + 1j*pi)
    zb = cumulative_simpson(np.exp(-ob)*np.exp(t), dx=h, initial=0)      # zeta(phi), phi = e^t
    zt = cumulative_simpson(np.exp(-ot)*(-np.exp(t)), dx=h, initial=0)   # zeta(-e^t)
    qb = np.exp(ob.real); qt = np.exp(ot.real)
    st_re = CubicSpline(t, zt.real); st_im = CubicSpline(t, zt.imag); sq = CubicSpline(t, qt)
    out = []
    for tt in np.linspace(-6.0, -1.0, 11):
        i = int(round((tt - tmin)/h)); z = zb[i]
        f = lambda s: (st_re(s)-z.real)**2 + (st_im(s)-z.imag)**2
        r = minimize_scalar(f, bounds=(t[i]-pi-1.0, t[i]-pi+1.0), method='bounded',
                            options={'xatol':1e-13})
        # normal distance to the other curve (insensitive to the tangential error of the search)
        tang = st_re(r.x, 1) + 1j*st_im(r.x, 1)
        dz = z - (st_re(r.x) + 1j*st_im(r.x))
        dist = abs((np.conj(tang)*dz).imag)/abs(tang)/abs(z)
        bern = (qb[i]**2 - sq(r.x)**2 - lam2)/lam2
        out.append((dist, abs(bern)))
    out = np.array(out)
    return out[:,0].max(), out[:,1].max()

k1 = 0.78674201 + 1.05355385j
k2 = 1.82375001 + 2.09108772j
# polish the roots
for _ in range(50):
    for name in ('k1','k2'):
        k = globals()[name]; d = (F(k+1e-6)-F(k-1e-6))/2e-6; globals()[name] = k - F(k)/d
print("roots: ", k1, k2, " |F| =", abs(F(k1)), abs(F(k2)))

cases = [("eigenmode kappa1", k1, *eigvec(k1)),
         ("eigenmode kappa2", k2, *eigvec(k2)),
         ("kappa1, wrong eigenvector", k1, eigvec(k1)[0], eigvec(k1)[1]*1.3),
         ("wrong exponent 0.6+0.8i", 0.6+0.8j, *eigvec(0.6+0.8j)),
         ("wrong exponent 1.0+1.0i", 1.0+1.0j, *eigvec(1.0+1.0j))]
print(f"{'case':32s} {'eps':>8s} {'curve mismatch':>16s} {'Bernoulli res.':>16s}")
for name, kap, A, C in cases:
    prev = None
    for eps in (1e-2, 1e-3, 1e-4):
        d, b = residuals(kap, A, C, eps)
        line = f"{name:32s} {eps:8.0e} {d:16.3e} {b:16.3e}"
        if prev is not None:
            line += f"   ratio {prev[0]/d:7.1f} {prev[1]/b:7.1f}"
        prev = (d, b); print(line)
# base state, numerical floor
print("base state (eps=0): ", residuals(k1, 0, 0, 0.0))
