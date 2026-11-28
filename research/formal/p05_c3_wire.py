"""Nonnegative base-128 integers in the chart-3 proof packet."""
MAGIC=b'C3COUNT1'

def vint(n):
    if n<0:raise ValueError('negative proof packet integer')
    data=bytearray()
    while n>=128:
        data.append(n%128+128);n//=128
    data.append(n)
    return bytes(data)

def integer(stream):
    n=shift=0
    while True:
        part=stream.read(1)
        if not part:raise EOFError('truncated chart-3 integer')
        k=part[0];n+=(k%128)<<shift
        if k<128:return n
        shift+=7
