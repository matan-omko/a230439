struct Z{
 using ull=unsigned long long;
 ull w[4]={};
 Z(ull a=0):w{a}{}
 explicit operator bool() const{return w[0]||w[1]||w[2]||w[3];}
 Z& operator+=(const Z& a){
    __uint128_t x=0;
    for(int i=0;i<4;i++){x+=__uint128_t(a.w[i])+w[i];w[i]=x;x>>=64;}
    if(x)abort();
    return *this;
 }
 friend ostream& operator<<(ostream& os,Z a){
    string s;
    do{
      __uint128_t x=0;
      for(int i=3;i>=0;i--){x=x<<64|a.w[i];a.w[i]=x/10;x%=10;}
      s.push_back('0'+x);
    }while(a);
    return os<<string(s.rbegin(),s.rend());
 }
};
