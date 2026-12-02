# Linearised edge problem about the Schmidt-Sparenberg state.
# Perturbation modes  ~ phi^kappa  (phi = velocity potential along the sheet).
# F(kappa) = (1+kappa)[(1+g) cos(pi kappa) - exp(-pi kappa) - g exp(pi kappa)] - (g-1) sin(pi kappa),  g = exp(2 pi)
import mpmath as mp
mp.mp.dps = 30
g = mp.e**(2*mp.pi)
def F(k):
    return (1+k)*((1+g)*mp.cos(mp.pi*k) - mp.e**(-mp.pi*k) - g*mp.e**(mp.pi*k)) - (g-1)*mp.sin(mp.pi*k)

# 1. imaginary axis: Re F(ik) > 0 for k != 0 ?
mn = min(mp.re(F(1j*mp.mpf(x)/1000))/ (mp.mpf(x)/1000)**2 for x in range(1,20001))
print("min Re F(ik)/k^2 on 0<k<=20 :", mp.nstr(mn,8))

# 2. zeros in a box by argument principle + root polishing
roots=set()
import itertools
for re in [x/4 for x in range(-24,25)]:
    for im in [y/4 for y in range(-40,41)]:
        try:
            r = mp.findroot(F, mp.mpc(re,im), tol=1e-20, maxsteps=60)
            if abs(F(r)) < 1e-12*max(1,abs(g*mp.e**(mp.pi*abs(mp.re(r))))) and abs(mp.re(r))<=6.5 and abs(mp.im(r))<=10.5:
                roots.add((round(float(mp.re(r)),8), round(float(mp.im(r)),8)))
        except Exception:
            pass
for r in sorted(roots):
    print(r)
