# tail bound for the tight set

bounds the chance that an honest signature of the tight set (N 256, k 5, l 4, q 531628033, nu_t 17, nu_w 20, tau 23, bound 1.15 times the root mean square norm at depth 1000) fails the verifier's norm check or does not fit the padded length, over the signing coins, for a key that meets six thresholds its holder can check. `tailbound.py` evaluates every number here.

```
$ python3 -I tailbound.py
norm check at the current factor 1.15:
  f 1.150 proved: ... log2 Pr <= -9.7
  f 1.150 model: ... log2 Pr <= -54.2
2^-64 proved: factor 1.244, estimate.py bits key 153 hint 136 msis 128, B_MSIS/q 0.617
2^-64 model: factor 1.162, estimate.py bits key 153 hint 136 msis 128, B_MSIS/q 0.595
2^-128 proved: factor 1.309, estimate.py bits key 153 hint 136 msis 127, B_MSIS/q 0.635
2^-128 model: factor 1.224, estimate.py bits key 153 hint 136 msis 128, B_MSIS/q 0.612
length at factor 1.15:
  fixed bits 25088, unary budget at 3480 bytes 2496, deterministic cap 3613 bytes
  padded to 3480: log2 Pr[does not encode] <= -4.6
  padded to 3496: log2 Pr[does not encode] <= -23.0
  padded to 3512: log2 Pr[does not encode] <= -50.3
  padded to 3520: log2 Pr[does not encode] <= -68.8
  padded to 3528: log2 Pr[does not encode] <= -86.9
$ python3 -I tailbound.py keys 400
depth 0: 400 of 400 keys within the thresholds, ...
depth 1000: 400 of 400 keys within the thresholds, ...
$ python3 -I tailbound.py check 20
identities held on 20 signatures, kappa_x 0.079, largest |c x|^2 over its bound 0.381
```

at the current bound and padding the proof gives 2^-9.7 for the norm check and 2^-4.6 for the length, against 0 failures in 3000 measured by `tail.py`. a factor of 1.244 and a padding of 3520 bytes give 2^-64 for each, and estimate.py puts msis at 128 bits there against 129 at 1.15. the set as committed (1.15 and 3480) is not proved to better than those two numbers. a failed check costs the signer a retry with fresh coins and nothing else, since the scheme has no rejection step that depends on the secret.

## setting

P = 2^nu_w, Pt = 2^nu_t, q = qw P + 1. R(x) = P floor((x + P/2)/P) for an integer x. the key is t = A s + e with s and e the sums over the path. th is t rounded to a multiple of Pt as `rsh` does, with the top interval wrapping to 0, and delta is the centred representative of th - t, so |delta_i| <= Pt/2 + 1. x = e + delta.

signing draws r and e' with every coefficient round(g), g normal of deviation sigma = sigma_w, sets a = A r mod q in [0, q), w = round((a + e') mod q), c from the hash, z = c s + r over the integers, and h = centred (w - round(A z - c th)) mod qw. since A z - c th = a - c x mod q, with v the integer negacyclic product c x (its coefficients are below q/2 under the thresholds) and j1, j2 in {-1, 0, 1} the wraps of a + e' and a - v into [0, q),

P h = X - Y mod qw P, X = R(a + e' + j1) - a, Y = R(a - v + j2) - a,

so |P h_i| <= |X_i - Y_i| because h is the representative of least absolute value, and |Y_i| <= |v_i| + 1 + P/2. the wraps need |e'_i| < q, which fails with chance below 2 exp(-q^2/(2 sigma^2)) a coefficient, zero at any precision here. `check` asserts these identities coefficient by coefficient on real signatures.

the model: c is the output of a random oracle on a fresh input, so c is independent of (r, e'). nothing else about c is used, every bound below holds for every c with tau coefficients of +-1. no assumption is made on a.

## the key thresholds

multiplication by X is an isometry of Z[X]/(X^N + 1), so for c = sum of tau signed monomials and x in the module, |c x|^2 = tau |x|^2 + sum over ordered pairs of distinct monomials of +-<X^p x, x> with p in 1..N-1, hence

|c x|^2 <= tau |x|^2 (1 + (tau - 1) kappa), kappa = max over p in 1..N-1 of |<X^p x, x>| / |x|^2,

the inner product summed over the k polynomials. also |(c x)_i| <= tau |x|_inf. the thresholds are |s| <= 55000, kappa_s <= 0.20, |s|_inf <= 10000, |x| <= 1.38 P, kappa_x <= 0.16, |x|_inf <= 75000. they give |c s|^2 <= 0.34 P^2, |v| <= 14.07 P, |c s|_inf <= 230000 and |v|_inf <= 1725000. 400 of 400 keys at depth 0 and 400 of 400 at depth 1000 met all six, with largest values 51221, 0.146, 7615, 1.347 P, 0.127 and 70294. the rate at which keys miss them is measured and not bounded. s and e are known to the signer only, so only the signer can check them.

## two moment bounds

lemma 1. for g normal of deviation sigma, a period P >= 1, an offset b and the continuous sawtooth saw(u) = P round(u/P) - u in [-P/2, P/2], E exp(t (g + saw(g + b))) <= (1 + eps) exp(t^2 (sigma^2 + P^2/12)/2) for every real t, with eps = 2 sum over k >= 1 of exp(-2 pi^2 sigma^2 k^2/P^2).

completing the square, the left side is exp(sigma^2 t^2/2) E exp(t saw(g' + b)) with g' normal of mean sigma^2 t. the density of g' mod P is (1/P)(1 + 2 sum_k exp(-2 pi^2 sigma^2 k^2/P^2) cos(.)) by poisson summation, which is at most (1 + eps)/P, and the mean of exp(t u) over u uniform in [-P/2, P/2] is sinh(tP/2)/(tP/2) <= exp(t^2 P^2/24).

with P = 1, round(g) = g + saw(g) is subgaussian with proxy sigma^2 + 1/12 up to a factor 1 + eps1, eps1 = 2 sum exp(-2 pi^2 sigma^2 k^2), below 10^-1000 here. for an integer a, R(a + round(g)) - a - 1/2 = g + saw(g + a + 1/2) at period P up to a set of measure zero, so Xhat = R(a + e') - a is 1/2 plus a variable that is subgaussian with proxy sigma^2 + P^2/12 up to a factor 1 + eps, for every a. eps is 1.5e-16 at sigma/P = 1.372.

lemma 2. if E exp(t W) <= K exp(t^2 pr/2) for every t, then for 0 <= 2 lam pr < 1 and every real m, E exp(lam (W + m)^2) <= K exp(lam m^2/(1 - 2 lam pr)) / sqrt(1 - 2 lam pr). write exp(lam u^2) = E exp(sqrt(2 lam) G u) over a standard normal G, exchange the expectations, and integrate the gaussian.

## the norm check

the check fails when S = |z|^2 + P^2 |h|^2 > B^2. condition on the key and c. the coefficients of r are independent, so by lemma 2 with W = r_i and m = (c s)_i,

E exp(lam |z|^2) <= (1 + eps1)^(Nl) exp(lam |c s|^2/(1 - tz)) (1 - tz)^(-Nl/2), tz = 2 lam (sigma^2 + 1/12).

condition further on r, which fixes a, v, j2 and Y. X_i differs from Xhat_i only when j1 is not 0 and a + e' sits on the one residue mod P where a shift by j1 changes the rounding, and then by P. so with y_i = Y_i - 1/2,

E exp(lam (X_i - Y_i)^2) <= (1 + eps) exp(lam y_i^2/(1 - th)) / sqrt(1 - th) + T, th = 2 lam (sigma^2 + P^2/12),

where T bounds the part of the expectation on that event: there |X_i - Y_i| <= |e'_i| + b with b = |y|_inf + 3P/2 + 1, the event with j1 = 1 lies in e' < 0 in one residue class and the event with j1 = -1 in e' > 0 in one class, the point masses of round(g) are at most exp(-(|x| - 1/2)_+^2/(2 sigma^2))/(sigma sqrt(2 pi)), and a function with one peak summed over a progression of step P is at most its integral over P plus its maximum. T is 2.4e-6 at the optimum. taking the product over the Nk independent coefficients of e' and then the expectation over r,

Pr[S > B^2] <= exp(-lam B^2) E exp(lam |z|^2) ((1 + eps)(1 + T))^(Nk) exp(lam |y|^2/(1 - th)) (1 - th)^(-Nk/2),

with |y| <= |v| + (P/2 + 3/2) sqrt(Nk). the script minimises over lam on a grid, any lam gives a valid bound. at 1.15: B^2 = 6069 P^2, |y|^2 <= 1021 P^2, bound 2^-9.7.

the loss is in Y. its rounding error is taken at P/2 in every coefficient and aligned with v, which gives |y|^2 <= 1021 P^2 where independent uniform errors would give about 107 + 38. the model line of the script assumes the rounding error of a - v is uniform on a period and independent across coefficients and of e', which moves it into the proxy (sigma^2 + P^2/6) and leaves |y| <= |v| + 1.5 sqrt(Nk). that is a heuristic about the low bits of A r, it is not proved and it is not implied by mlwe in any way i could show. under it the bound at 1.15 is 2^-54.2. the same heuristic with typical v predicts norm/B of mean 0.8696 and deviation 0.0128, and `tail.py` measured 0.869 and 0.013 over 3000 signatures.

## the length

a coefficient of z costs 22 bits plus floor(|z_i|/2^20) and one of h costs 2 bits plus |h_i|, 25088 fixed bits in all, so 3480 bytes hold 2496 unary bits.

deterministic cap: the squares of the unary values floor(|z_i|/P) and |h_i| sum to at most (|z|^2 + P^2 |h|^2)/P^2, so the unary total of anything that passes the norm check is at most the largest sum of 2304 non-negative integers whose squares sum to at most B^2/P^2 = 6069, which is 2304 + floor(3765/3) = 3559, and the encoding is at most 3613 bytes. this holds for every accepted signature, honest or not, and is above 3480.

chernoff: r_i is symmetric with one peak, so floor(|m + r_i|/P) is largest in law at |m| = |c s|_inf, and its moment generating function there is a finite sum of normal tail differences. h_i = J - J2 plus at most 1 on the wrap event, J = floor((a + e' + P/2)/P), J2 an integer within (|v_i| + 1 + P/2)/P of a/P. shifting a by multiples of P changes nothing, so a ranges over [0, P), cut into 512 buckets. on a bucket J lies between its values at the two ends, so E exp(t |J - J2|) is at most the expectation of the larger of the two, maximised over the bucket and over every J2 that a given bound beta on |v_i| allows. this gives g(beta), a step function bounding the log moment generating function, and constants A, C with g(beta) <= A + C beta^2 on the steps, so the sum over coefficients is at most Nk A + C |v|^2. the wrap event is added as for the norm. coefficients beyond the encoder's range (|z_i| >= 16 P or |h_i| > 31) add 2^-89.3 by a union bound. result: 2^-4.6 at 3480, 2^-50.3 at 3512, 2^-68.8 at 3520, 2^-86.9 at 3528.

## the margin set

`RG_SET=margin python3 -I tailbound.py` runs the same bounds for the margin set (q 536608769, nu_t 15, nu_w 18, table 2's bound, z with 20 low bits and h with 2). the unary part of z is floor(|z_i|/2^20) and of h is floor(|h_i|/4), so the moment generating functions are taken of those, and the threshold on |x|_inf is 26000 since delta is at most 2^14 + 1. 400 of 400 keys met the thresholds at depths 0 and 1000 (`keys 400`) and the identities held on 20 signatures (`check 20`).

      padded to 3720: log2 Pr[does not encode] <= -26.7
      padded to 3736: log2 Pr[does not encode] <= -60.4
      padded to 3752: log2 Pr[does not encode] <= -89.3

the norm check fails with chance at most 2^-2493 since the bound is about twice the honest norm. at the committed 3752 bytes the length term is 2^-103.8 and the 2^-89.3 is the union bound on coefficients beyond the encoder's range.

## what is and is not proved

proved, given the random oracle model for c and a key within the thresholds: the two inequalities above. numeric: their evaluation in double precision, the two one-dimensional integrals behind T by the trapezoid rule, the grid over lam and t (which only costs tightness), and sums over J truncated at 16 P, which drops mass below 1e-30. measured only: how often keys meet the thresholds. model only: the 2^-54.2 line and the other lines marked model.

the bounds cover the sampler of `toy.py`, round of a continuous normal. for an exact discrete gaussian on Z lemma 1 holds with proxy sigma^2 + P^2/12 and factor (1 + eps)/(1 - eps), by the smoothing lemma for PZ in Z and the fact that a shifted gaussian sum over Z is at most the centred one, and the point mass bound becomes exp(-x^2/(2 sigma^2))/(sigma sqrt(2 pi)), so the same numbers hold to the digits shown. a convolution sampler is covered up to its statistical distance from the discrete gaussian times 2304 draws, which is not bounded here. depth enters only through the thresholds on s and x, so a key at any depth that meets them is covered.

not done: a proof that the low bits of A r are close to uniform, which is what separates 2^-9.7 from 2^-54.2. a bound on the fraction of keys outside the thresholds. the params.h, the vectors and the 5448 byte figure still use 1.15 and 3480, and moving to 1.244 and 3520 makes a spend 5488 bytes.
