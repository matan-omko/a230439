from math import isqrt
def primes(k,bits):
    ans=[]
    for x in range((1<<bits)-1,2,-2):
        if all(x%d for d in range(3,isqrt(x)+1,2)):
            ans.append(x)
            if len(ans)==k:return ans
if __name__=='__main__': print(*primes(7,24))
