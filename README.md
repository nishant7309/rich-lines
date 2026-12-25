# Rich lines on n² points

Point sets in the plane where many lines contain exactly n of the points and no line contains more.
All coordinates are exact, so every count can be verified independently.

| n | points | lines of n | file |
|---|---|---|---|
| 6 | 36 | 22 | `k6_n36.json` |
| 7 | 49 | 26 | `k7_n49.json` |
| 8 | 64 | 28 | `k8_n64.json` |
| 8 | 63 | 28 | `k8_n63.json` |
| 9 | 81 | 32 | `k9_n81_32.json` |
| 10 | 100 | 36 | `k10_n100_36.json` |
| 11 | 121 | 39 | `k11_n121_39_D9.json` |
| 12 | 142 | 42 | `k12_n142_r42.json` |
| 13 | 169 | 42 | `k13_n169_42.json` |
| 14 | 196 | 49 | `k14_n196_49.json` |
| 15 | 225 | 50 | `k15_n225_50.json` |
| 16 | 256 | 54 | `k16_n256_54.json` |
| 25 | 625 | 81 | `k25_n625_81.json` |
| 26 | 676 | 85 | `k26_n676_85.json` |

N. D. Elkies ([arXiv:math/0612749](https://arxiv.org/abs/math/0612749), Question 1a) asked whether 3n+3 is the maximum
for even n. The sets for n = 6, 8, 10, 12, 14, 16 and 26 have more lines than that. The count for n = 7 is not new: it also
follows from an arrangement of X. Roulleau ([arXiv:2306.01053](https://arxiv.org/abs/2306.01053), Example 21).

## Format

- `n` is the number of points in the file, `k` the number of points per line, `rows` the number of such lines.
- Each point is a triple `[a, b, c]` of homogeneous coordinates. Every entry is a list of integers `[e0, e1, e2, ...]`
  that stands for `e0 + e1*z + e2*z^2 + ...`, where `z = exp(2*pi*i/zeta_order)`.
- If `c` is not 0, the point is the complex number `a/c`, that is, `(x, y) = (Re(a/c), Im(a/c))`.
  If `c = 0`, it is the point at infinity in the direction with angle `t`, where `a/b = exp(2*i*t)`. A projective map makes all points finite.
- Three points lie on one line exactly when the 3 by 3 determinant of their triples is 0.

## Status

Counted by separately written programs; not yet peer reviewed. The sets were found with substantial use of Claude (Anthropic).

Nishant Bhargava, Purdue University
