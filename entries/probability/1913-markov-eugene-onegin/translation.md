<!-- AI-drafted translation from the Russian; page numbers follow the original. -->

*Translated from the Russian original in* Izvestiya Imperatorskoi akademii nauk *(Bulletin de l'Académie Impériale des Sciences de St.-Pétersbourg), 6th series, vol. 7, no. 3 (1913), pp. 153–162 (presented at the meeting of the Physico-Mathematical Section on 23 January 1913), read from the page images of the scan on the [Internet Archive](https://archive.org/details/izviestiiaimpera671111913impe). Draft translation by Gemini (AI), not yet checked by a second reader. The printed page numbers are given as [p. 154] etc. The paper has no section numbers or numbered equations. The original's barred equals sign (meaning "approximately equal to") is rendered as $\approx$, and decimal commas as decimal points. Apparent errors or misprints are kept as printed and flagged in [square-bracketed translator's notes].*

---

## An example of statistical investigation of the text of "Eugene Onegin" illustrating the connection of trials in a chain

**A. A. Markov.**

*(Presented at the meeting of the Physico-Mathematical Section on 23 January 1913.)*

Our investigation concerns a sequence of $20\,000$ Russian letters, not counting `ъ` and `ь`, in A. S. Pushkin's novel *Eugene Onegin*, which fills the entire first chapter and sixteen stanzas of the second.

This sequence furnishes us with $20\,000$ connected trials, each of which yields a vowel or a consonant letter.

Accordingly, we assume the existence of an unknown constant probability $p$ for a letter to be a vowel, and we seek an approximate value of the number $p$ from observations, counting the number of vowels and consonants that appear. Besides the number $p$ we shall find, likewise from observations, approximate values of two numbers $p_1$ and $p_0$ and four numbers $p_{1,1}$, $p_{1,0}$, $p_{0,1}$, $p_{0,0}$, representing the following probabilities: $p_1$ — for a vowel to follow a vowel, $p_0$ — for a vowel to follow a consonant, $p_{1,1}$ — for a vowel to follow two vowels, $p_{1,0}$ — for a vowel to follow a consonant preceded by a vowel, $p_{0,1}$ — for a vowel to follow a vowel preceded by a consonant, and finally, $p_{0,0}$ — for a vowel to follow two consonants.

These notations are in agreement with those adopted in my paper "On a case of trials connected in a complex chain" [*Объ одномъ случаѣ испытаній связанныхъ въ сложную цѣпь*]; when referring to the paper "Investigation of a remarkable case of dependent trials" [*Изслѣдованіе замѣчательнаго случая зависимыхъ испытаній*], $p_0$ must be equated to $p_2$. The opposite probabilities, for a letter to be a consonant, we shall denote, as is our custom, by the letter $q$ with the same subscripts.

In seeking the number $p$, we first find $200$ approximate values for it, from which we then derive the arithmetic mean.

**[p. 154]** Namely, we divide the entire sequence of $20\,000$ letters into $200$ separate sequences of $100$ letters each and count how many vowels are in each hundred letters: we obtain $200$ numbers which, upon division by $100$, give $200$ approximate values of $p$.

In counting the number of vowels we have in mind preserving the possibility of forming other combinations of $100$ letters; each of our hundreds we arrange in a square of ten rows and ten columns, preserving the order of the letters:

$$
\begin{array}{rrrrrrrrrr}
1 & 2 & 3 & 4 & 5 & 6 & 7 & 8 & 9 & 10 \\
11, & 12, & 13, & 14, & 15, & 16, & 17, & 18, & 19, & 20 \\
\cdots & \cdots & \cdots & \cdots & \cdots & \cdots & \cdots & \cdots & \cdots & \cdots \\
91, & 92, & 93, & 94, & 95, & 96, & 97, & 98, & 99, & 100.
\end{array}
$$

We count how many vowels are in each column separately, and combine the numbers in pairs:

$$1\text{st and } 6\text{th}, \quad 2\text{nd and } 7\text{th}, \quad 3\text{rd and } 8\text{th}, \quad 4\text{th and } 9\text{th}, \quad 5\text{th and } 10\text{th}.$$

We thus obtain for each hundred letters five numbers, denoted by us by the symbols

$$(1,6), \quad (2,7), \quad (3,8), \quad (4,9), \quad (5,10);$$

their sum

$$(1,6) + (2,7) + (3,8) + (4,9) + (5,10)$$

equals the number of vowels in this hundred.

Combining $500$ letters together, we can form five new hundreds of letters: the first — from the first and sixth columns, the second — from the second and seventh columns, and so on.

The number of vowels in these new hundreds is evidently determined by the sums

$$\Sigma(1,6), \quad \Sigma(2,7), \quad \Sigma(3,8), \quad \Sigma(4,9), \quad \Sigma(5,10),$$

consisting of the corresponding five addends.

The results of our count are given in forty small tables, each of which contains: in the first row — five numbers $(1,6)$ and their sum, in the second row — five numbers $(2,7)$ and their sum, and so on, and in the last row — the number of vowels in the first hundred, in the second hundred, and so on, and finally the number of vowels in all five hundreds, diminished by $200$ to save space.

**[p. 155]** *[Translator's note: In each of the forty $6 \times 6$ tables below, the rightmost column of the first five rows (the five row sums $\Sigma(1,6), \ldots, \Sigma(5,10)$) and the first five entries of the sixth row (the five column sums, i.e. the vowel counts in the five consecutive hundreds) are printed in boldface in the original; the bottom-right entry (total vowels minus $200$) is printed in ordinary type.]*

```text
 6  8 11 11 13 49   16 11  9  8  7 51   14 12  7  3  6 42    5 11 10  6 10 42   10  6  6  6  7 35
12 11  7  7  5 42    4  8  9 11 10 42    5  5 11  9 11 41   12  8  8 11  7 46    9 12 15  6  9 51
 6  6  6  7 13 38    9  9  9  7 10 44    8 10  6 10  7 41    7  7 12 10  9 45    9  3  6 10  9 37
 8 10 11  9  4 42   12  9  6 10  7 44   11 11  8  3 10 43    8 12  7  9  9 45    9 11  8  5  6 39
10 11  5 10  8 44    3  8 10  8  9 38    4  4 11 14  8 41   12  8 10  9  8 47    9 10 10 10  9 48
42 46 40 44 43 15   44 45 43 44 43 19   42 42 43 39 42  8   44 46 47 45 43 25   46 42 45 37 40 10

 8  7  8  7 10 40   11 11  8  7  7 44   11 10 10 12  6 49   12  9  8 10 10 49    8  9  9  5  8 39
10  9  9  8  8 44    9  6 10 11 11 47    4  4  9  7  9 33    3 10 12  9 10 44    7  9  9 11  7 43
 8  9  8  8  8 41   12  9  9  5  6 41   11 13  6  9 10 49   11 11  6 11 10 49   10  6  6  9  9 40
10  6 13  6 12 47   10  8  6 11 11 46    6  7 11  8  6 38   10  8 11  6  7 42    7  8 15  6  9 45
 8 12  5 13  6 44    7  6  8  9  8 38    8  6 10  7 12 43    6  8  7  9  6 36   11  7  6 11 10 45
44 43 43 42 44 16   49 40 41 43 43 16   40 40 46 43 43 12   42 46 44 45 43 20   43 39 45 42 43 12

 7  7  7  7  9 37   12  7  7  6  8 40    7  4 11  5  7 34    5  5  7  5  9 31    8  6  5 14 11 44
 9 13  6  8  4 40    6  8  7 10  8 39   11 14  9 11  9 54   12  6 10 10  8 46    8 12 10  7  4 41
 9  7 11 12 14 53    9 10 10  8  7 44    7  6  9  8  9 39    8 14 11 11 10 54    8 10  9  8 14 49
 7 11  8  9  7 42    9  5  6  7  7 34   10  9  8 10  5 42    4  3  9  5  9 30    9  5  9  9  6 38
 8 10 10 11  9 48    7 11  9 13  7 47   11 10  8  9 11 49   13 14  9 11  7 54    8 13 11  5 10 47
40 48 42 47 43 20   43 41 39 44 37  4   46 43 45 43 41 18   42 42 46 42 43 15   41 46 44 43 45 19

10  9 13  6 12 50    4 11 10 12  5 42    5 11 10  6  5 37    4  4 10 11  5 34   13 11 13 10 10 57
 8  8  8  9  5 38   14  9  8  7 14 52    8  9  8 10 10 45    6 12  9  8 10 45    7 10  9  6  2 34
10 10  8  9 10 47    4  8  9  8  4 33    8  8  6  9  9 40   13  4 10  8  6 41    8  8  7  8 12 43
 7  9 10  7 10 43    8 14 11 12  6 51   10  6  9  7  6 38    7 10  7 12 11 47    9 11  9 10  6 45
 9  8  3 11  7 38   11  6  7  4 14 42   11  9  8 10 12 50    9 13  8  1  8 39    6  3  7  9  9 34
44 44 42 42 44 16   41 48 45 43 43 20   42 43 41 42 42 10   39 43 44 40 40  6   43 43 45 43 39 13

11  6  8  9  5 39   10 10  4  7  9 40   10  8  7  8  8 41   10  3 11 13  5 42    8  8 13  5  8 42
 6 10  6  8 13 43   11 10 13 13  9 56    6  9  9  8  7 39    7 11  9  7 10 44    9 10  7 14  9 49
10  5 11 11  6 43   10  7  5  9  6 37   15  9 11 13  9 57   10 10  4  7  7 38    9 11  6  8  7 41
 9 12  6  8 10 45   10  5  8 10 10 43    5 10  5  4  7 31    7  7 14 13  7 48    7  9 12  6  9 43
 7 11  9 10 10 47    6 13 10  5  6 40    8  9 10 12  9 48   11  9  9  6 15 50   10  9  9 12  9 49
43 44 40 46 44 17   47 45 40 44 40 16   44 45 42 45 40 16   45 40 47 46 44 22   43 47 47 45 42 24

12  7 12  5 12 48   10 14  7  6  6 43    9  6  7 10  5 37   12 13  5  9 11 50    5 11  8 12 10 46
10  8  5 13  4 40    4  6  8 10 14 42   11 10  7  8  9 45    7  7 10  5  8 37   12  8  9  8  6 43
10 13  8  7  9 47   13  6 12  8  5 44   10 10  9  9 10 48    7  7  9 14  7 44    8 11  9  8  7 43
 9  4 12  6  9 40    7 13  5  8 10 43    8  6 12 10 10 46   12 13  7  8 10 50    8  5  7 11  8 39
 4 12  9  9  8 42    8  5 15 10  9 47    9 11  8  5 11 44    4  4 12 11  9 40   11 11 10  6  8 46
45 44 46 40 42 17   42 44 47 42 44 19   47 43 43 42 45 20   42 44 43 47 45 21   44 46 43 45 39 17

 9 11 10  6 13 49    5  9  7 10  6 37    8  6  8  7 14 43    7  9  8  6  7 37    9 11 11  8  8 47
 9  8  6  8  6 37   10  9 11  7  7 44    8 14 13  8  4 47    9  8  6 10 11 44   10  8  5  9 10 42
 7  7 12 10  9 45   11 11 11 10  8 51   12  4  6  9 11 42   10  9 10  8 10 47    6  8 16 12 11 53
12 12  6  8  8 46    7  7  5 10 10 39    6  8  9 10  8 41    8  7  4  9  4 32   12 11  5  7  8 43
 5  7  9 11  4 36   13  8  9  8 10 48    6  8 11  8  6 39   11  8 10  8  9 46    6  5  9 10  8 38
42 45 43 43 40 13   46 44 43 45 41 19   40 40 47 42 43 12   45 41 38 41 41  6   43 43 46 46 45 23

 5  7  4  3  7 26    4  7  9 11 10 41   10  8  7  8  7 40   12 10 11  4  5 42   12 13  6  6 10 47
14 10 13  9  5 51   10  7  9  4  9 39   10  8 11 10  7 46    5  9 10 11 11 46    6  3 10 10  4 33
 7  8  6  8  9 38    8 13  9 12 10 52    6 11 11 10 10 48   10  8 10  7 13 48   11 11  9  7 14 52
 7 10  9  5  9 40    7  5  7  7 12 38   12  8  7  6  5 38   11  8  8 11  5 43    5  8  8  9  9 39
 9 10 11 16  7 53   13 10 10  9  5 47    5  9 11 12 11 48    4  8  8  9 11 40   11  6 11 12  7 47
42 45 43 41 37  8   42 42 44 43 46 17   43 44 47 46 40 20   42 43 47 42 45 19   45 41 44 44 44 18
```

**[p. 156]** Let us dwell on the collection of numbers

$$42,\ 46,\ 40,\ 44,\ 43,\ 44,\ 45,\ 43,\ \ldots$$

standing in the last rows of our $40$ small tables and showing how many vowels are found in consecutive hundreds of the text:

1) мой дядя самых честных правил когда не в шутку занемог он уважат себя заставил и лучше выдумат не мог его примѣр другим на ($42$ vowels)
2) ука но боже мой какая скука с болным сидѣт и ден и ноч не отходя ни шагу проч какое низкое коварство полуживаго забавлят ем ($46$ vowels)

and so on.

Counting how many times each number occurs in this collection, we construct a new small table:

| 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 6 | 18 | 12 | 31 | 43 | 29 | 25 | 17 | 12 | 2 | 1 |

Here in the first row are given all the numbers entering into our collection, and beneath them, in the second row, is indicated how many times they occur.

With the help of this table we easily find their arithmetic mean

$$43 + \frac{29 + 25 \times 2 + 17 \times 3 + 12 \times 4 + 2 \times 5 + 6 - 31 - 12 \times 2 - 18 \times 3 - 6 \times 4 - 5 - 3 \times 6}{200} = 43.19$$

and from this we deduce

$$p \approx 0.4319 \approx 0.432.$$

We compute the sum of squares of their deviations from $43.2$; it turns out to be equal to

$$1022.8,$$

which upon division by $200$ gives us the number

$$5.114,$$

which may be taken as an approximate value of the mathematical expectation of the square of the deviation of any one of our $200$ numbers from their common mathematical expectation, approximately equal to $43.2$. Finally, the number

$$\frac{5.114}{200} = 0.02557$$

represents an approximate value of the mathematical expectation of the square of the error in determining $100p$ by the equality

$$100p \approx 43.2.$$

**[p. 157]** Such a conclusion is connected with the usual assumption of the method of least squares that we are dealing with independent quantities. This assumption is justified in the present case no worse than in many others, since the connection between the numbers, by the manner of obtaining them, is very weak.

One may also note a certain agreement of our results with the well-known law of error associated with the names of Gauss and Laplace; for example, the quantity called the probable error is approximately equal in our case to

$$0.67 \cdot \sqrt{5.11} \approx 1.5$$

and correspondingly between

$$43.2 - 1.5 = 41.7 \quad \text{and} \quad 43.2 + 1.5 = 44.7$$

there lie $103$ numbers, i.e., about half of them: $31$ times the number $42$, $43$ times the number $43$, and $29$ times the number $44$.

Consistent with the independence of our quantities is the fact that, combining them by twos, by fours, and by fives and computing for these $100$, $50$, and $40$ combinations the sums of squares of their deviations from

$$86.4, \quad 172.8, \quad \text{and} \quad 216,$$

we obtain the numbers

$$827.6, \quad 975.2, \quad 1004,$$

which do not differ very strongly from the number found earlier,

$$1022.8.$$

Passing from hundreds of trials to individual trials, we observe that the number

$$\frac{5.114}{100} = 0.05114$$

differs strongly from

$$0.432 \times 0.568 = 0.245376:$$

the coefficient of dispersion (we depart slightly from the usual terminology, according to which one should extract the square root of the number we have called the coefficient of dispersion) turns out to be equal to

$$\frac{5114}{24537.6} \approx 0.208,$$

i.e., it amounts to about $\frac{1}{5}$, which is admirably explained by the connection of our trials.

**[p. 158]** To elucidate this connection, even if not completely, an approximate calculation of the above-mentioned probabilities $p_1$ and $p_0$ can serve us.

Looking through the entire text of $20\,000$ letters, we count how many sequences

$$\text{vowel, vowel}$$

occur in it; we obtain the number $1104$, which upon division by the number of all vowels in the text gives for $p_1$ the following approximate value

$$\frac{1104}{8638} \approx 0.128.$$

In a similar manner, counting the number of sequences

$$\text{consonant, consonant}$$

and dividing it by $11\,362$, we could find an approximate value of $q_0$ and then $p_0 = 1 - q_0$. But one can replace this tedious direct count by the following. Subtracting $1104$ from $8638$, we find the number of consonants

$$7534$$

following vowels, and since, except for the first, all consonants must follow either a vowel or a consonant, the number of sequences

$$\text{consonant, consonant}$$

is determined by the difference

$$11361 - 7534 = 3827.$$

From this we immediately obtain for $p_0$ the approximate value

$$\frac{7534}{11361} \approx \frac{7534}{11362} \approx 0.663.$$

We see that the probability for a letter to be a vowel changes considerably depending on whether it is preceded by a vowel or a consonant; the difference $p_1 - p_0$, denoted by us by the letter $\delta$, turns out to be equal to

$$0.128 - 0.663 = -0.535.$$

If we now assume that our sequence of $20\,000$ letters forms a simple chain, then with

$$\delta = -0.535$$

we may take as the theoretical coefficient of dispersion, according to "Investigation of a remarkable case of dependent trials", the number

$$\frac{1 + \delta}{1 - \delta} = \frac{465}{1535} \approx 0.3;$$

**[p. 159]** of course, this number does not completely coincide with the one we obtained earlier,

$$0.208,$$

but in any case it comes closer to it than the number unity, corresponding to the case of independent trials.

If, however, we consider our sequence as a complex chain and apply to it the conclusions of the investigation "On a case of trials connected in a complex chain", we can bring the theoretical coefficient of dispersion into still better agreement with the empirical one.

To this end we count how many combinations

$$\text{vowel, vowel, vowel}$$

and

$$\text{consonant, consonant, consonant}$$

occur in our sequence; the number of the former combinations, by my count, turns out to be $115$, and of the latter — $505$. Dividing these numbers by those found earlier,

$$1104 \quad \text{and} \quad 3827,$$

we obtain the approximate equalities

$$p_{1,1} \approx \frac{115}{1104} \approx 0.104, \qquad q_{0,0} \approx \frac{505}{3827} \approx 0.132.$$

In order now to apply to our case the conclusions of the paper just mentioned, we set

$$p \approx 0.432, \quad q \approx 0.568, \quad p_1 = 0.128, \quad q_1 = 0.872, \quad p_0 = 0.663, \quad q_0 = 0.337,$$

$$p_{1,1} = 0.104, \quad q_{0,0} = 0.132$$

and from these numbers we find

$$\delta = -0.535, \qquad \varepsilon = \frac{-24}{872} \approx -0.027, \qquad \eta = -\frac{205}{663} \approx -0.309.$$

We then turn to the expression for the coefficient of dispersion

$$\frac{\{q(1 - 3\varepsilon)(1 - \eta) + p(1 - 3\eta)(1 - \varepsilon) - 2(1 - \varepsilon)(1 - \eta)\}(1 - \delta) + 2(1 - \varepsilon\eta)}{(1 - \delta)(1 - \varepsilon)(1 - \eta)} =$$

$$= \frac{1 + \delta}{1 - \delta}\left\{\frac{1 + \varepsilon}{2(1 - \varepsilon)} + \frac{1 + \eta}{2(1 - \eta)}\right\} + \frac{(q - p)(\eta - \varepsilon)}{(1 - \varepsilon)(1 - \eta)},$$

which corresponds to the conditions of that paper and is derived in it.

Substituting into this the values we have found for

$$p,\ q,\ \delta,\ \varepsilon,\ \eta$$

**[p. 160]** and carrying out the calculations, we obtain for the coefficient of dispersion the number

$$0.195,$$

which agrees so well with the number found by general rules, independently of our special assumptions,

$$0.208,$$

that closer agreement could hardly be demanded.

Of course, one cannot assert that our example satisfies the theoretical conditions in all their fullness; on the other hand, one can hardly doubt that the agreement of numbers we have noted is not accidental and is connected with a certain agreement between the theoretical assumptions and the conditions of the example.

We pass to the other distribution of the $20\,000$ letters into hundreds that we carried out. We construct for it a table of frequencies of the various numbers, similar to the previous one:

| 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | 1 | 2 | 1 | 3 | 5 | 1 | 2 | 9 | 13 | 12 | 13 | 11 |

| 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 16 | 15 | 10 | 10 | 16 | 10 | 10 | 5 | 5 | 3 | 3 | 3 | 0 | 1 | 2 |

The arithmetic mean of these new $200$ numbers equals the previous one,

$$43.19.$$

The sum of squares of their deviations from $43.2$, however, is considerably larger than the previous one; namely, it equals

$$5788.8.$$

Here we should dwell on the condition of independence of quantities usually associated with the method of least squares (see Chapter VII of my book *Calculus of Probabilities* [*Исчисленіе вѣроятностей*]); let us recall what this condition is needed for. It is necessary in finding the weight of the final result expressed by equality (21) and in computing the mathematical expectation of $W$, which gives us an approximate value of $k$ **[p. 161]** (see my book). But this condition turns out to be superfluous if we, first, set aside the question of the weight of equality (21) and, second, replace $\xi$ in the expression for $W$ by the number $a$, which we then treat as equal to $a_0$, neglecting the difference $a - a_0$. Then two equalities lie at the foundation of our reasoning,

$$\text{m. e. } \frac{p' x' + p'' x'' + \ldots + p^{(n)} x^{(n)}}{p' + p'' + \ldots + p^{(n)}} = a$$

and

$$\text{m. e. } \frac{p' (x' - a)^2 + p'' (x'' - a)^2 + \ldots + p^{(n)} (x^{(n)} - a)^2}{n} = k,$$

which do not require independence of the quantities

$$x',\ x'',\ \ldots,\ x^{(n)}.$$

On the basis of such equalities, relying on the law of large numbers, we set

$$a \approx \frac{p' a' + p'' a'' + \ldots + p^{(n)} a^{(n)}}{p' + p'' + \ldots + p^{(n)}} = a_0$$

and

$$k \approx \frac{\Sigma\, p^{(i)} (a^{(i)} - a)^2}{n} \approx \frac{\Sigma\, p^{(i)} (a^{(i)} - a_0)^2}{n}.$$

Only the theorem on the weight of the final result, expressed by the well-known equality (22), falls away: the weight of the result equals the sum of the weights of the components.

In the present case each of our $200$ numbers represents a sum of almost independent quantities; on the other hand, the sums themselves are connected in groups of five, so that only forty of them can be considered independent. We have $40$ groups of $500$ letters; in each hundred there are no adjacent letters of the text, which accounts for the independence of the addends we noted; on the other hand, in each group the letters of the first hundred are adjacent to the letters of the second hundred, the letters of the second to the letters of the first and third, and so on, by virtue of which our numbers are connected in groups of five, as stated above.

Under such conditions, according to the explanations just given, the number

$$\frac{5788.8}{200} = 28.944$$

can be regarded as an approximate value of the mathematical expectation of the square of the deviation of our new $200$ numbers

$$49,\ 42,\ 38,\ 42,\ 44,\ \ldots$$

from their mathematical expectation, approximately equal to

$$43.2.$$

**[p. 162]** And passing from hundreds of letters (trials) to individual letters, we now observe that the number

$$0.28944$$

does not differ very strongly from

$$0.432 \times 0.568 = 0.245376:$$

the coefficient of dispersion turns out to be equal to

$$\frac{28944}{24537.6} \approx 1.18.$$

If, however, we turn to the final result

$$43.19,$$

the mathematical expectation of the square of its error can no longer be expressed by the number

$$\frac{28.944}{200} = 0.14472,$$

in view of the connection of our numbers

$$49,\ 42,\ 38,\ 42,\ 44,\ \ldots;$$

on the contrary, this mathematical expectation can, according to the results of the original distribution of letters into hundreds, be expressed—approximately, of course—by the number

$$\frac{5.114}{200} = 0.02557.$$

The connection of the numbers just mentioned manifests itself when combining them into sums of two, of four, and especially of five. Computing for these $100$, $50$, and $40$ combinations the sums of squares of their deviations from

$$86.4, \quad 172.8, \quad \text{and} \quad 216,$$

we obtain instead of the number

$$5788.8$$

the following:

$$3551.6, \qquad 3089.2, \qquad 1004,$$

*[Translator's note: Computing directly from the $40$ tables on p. 155, the exact sum of squared deviations from $172.8$ for the $50$ consecutive sums of four is $3087.2$, not $3089.2$ (a discrepancy of $+2$, either a carrying slip or a misprint of `7` as `9`). The other two values, $3551.6$ and $1004$, are exact.]*

the last of which is nearly six times smaller than the number $5788.8$.
