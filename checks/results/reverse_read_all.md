# Reverse read, second method: the reader itself on every tour

~~~
geometry      distinct sample masks per arc: 3:96 4:48
samples       C reader = core reverse_read on 24000 of 24000 prefix pictures; misreads among them 2730
rule tours    8848512 tours x 24 prefixes = 212364288 pictures: misreads 0, order errors 0, forks 0
no rule       first turn 0: 191888384 tours, full picture read exactly 75838162, misread 116050222
no rule       first turn 1: 191888384 tours, full picture read exactly 75838162, misread 116050222
no rule       first turn 2: 191888384 tours, full picture read exactly 74762158, misread 117126226
no rule       first turn 3: 191888384 tours, full picture read exactly 74762158, misread 117126226
no rule       first turn 4: 191888384 tours, full picture read exactly 66005996, misread 125882388
no rule       first turn 5: 191888384 tours, full picture read exactly 65996228, misread 125892156
no rule       1151330304 tours, full picture read exactly 433202864 (37.6263%), misread 718127440
verdict       the reader itself agrees with the proof: every rule tour reads at every prefix; without the rule exactly 433,202,864 full pictures read
~~~
