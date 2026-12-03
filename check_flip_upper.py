"""Compare the perturbation coefficient with the interval sum over every short sign word."""
from fractions import Fraction as F
from itertools import product


def coefficient(signs,omega):
    # Track [epsilon^2] of the constant part and [epsilon] of both modes.
    # The normalized constant input has [epsilon^0] equal to one throughout.
    c=x=y=F(0)
    for s in signs:
        c,x,y=c-s*x,s*(1-omega*y),s*omega*x
    return c


def interval_sum(signs,omega):
    tau=[1]
    for s in signs:tau.append(tau[-1]*s)
    return sum((-1)**k*omega**(2*k-2)*sum(tau[i]*tau[i+2*k] for i in range(len(tau)-2*k))
               for k in range(1,len(signs)//2+1))


if __name__=='__main__':
    count=0
    for n in range(1,13):
        for signs in product((-1,1),repeat=n):
            for omega in (F(1,3),F(3,5)):
                assert coefficient(signs,omega)==interval_sum(signs,omega)
                count+=1
    print('checked two exact perturbation coefficients on',count//2,'orientation words')
