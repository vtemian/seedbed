n = 10
total = 0
while n > 0:
    if n % 2 == 0:
        total += n
    else:
        total -= 1
    n -= 1
else:
    print(total)
print('done')
