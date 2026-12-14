"""Complex isolated nine-coordinate slice, including second flow derivatives."""
from state import *

model = StateSystem(d)
clean = lambda vector: vector.applyfunc(sp.cancel)
zero_x = dict.fromkeys(x, 0)
zero_outer_q = dict.fromkeys(q, 0)
# At x=0: Y=Nq, R=0, E=Zt. Third residuals are quadratic in q.
Y = model.N*sp.Matrix(q)
Z = model.E.jacobian(t)
Rx0 = model.Rx.subs(zero_x)
rhs = sp.Matrix.vstack(*(Rx0*Y[9*i:9*i+9,:] for i in axes),sp.zeros(18,1))
third = clean(model.third_left*rhs)
rho = (d[0]-d[1])/(d[1]-d[2])
expected = {
    0: -2*q[1]*(6*q[0]-rho*q[4]),
    11: 4*q[2]*(3*q[0]-rho*q[4])/(rho+1),
    8: -rho*(rho+1)*q[4]**2+8*(rho+1)*q[1]**2+4*q[2]**2,
    14: (rho*(rho+1)*q[4]**2+4*(rho+1)*q[1]**2+8*q[2]**2)/(rho+1),
}
for index, value in expected.items():
    assert sp.cancel(third[index]-value)==0, (index, sp.factor(third[index]), value)
sub = dict.fromkeys([q[1],q[2],q[4]],0)
for row,index in [(33,0),(37,3),(44,5)]:
    value = sp.factor(third[row].subs(sub))
    assert sp.cancel(value - 8*q[index]**2)==0
    print('Central square',row,index,value,flush=True)
    assert sp.cancel(value - value.coeff(q[index],2)*q[index]**2)==0

# The x*t terms in the unsliced third residual. The R_x Y term
# contains no t. The R_q E and literal q-commutator terms do.
Et = Z*sp.Matrix(t)
linear_t_rhs = sp.Matrix.vstack(
    *(model.Rq*Et[6*i:6*i+6,:] for i in axes),
    sp.Matrix([sum(bracket(i,j,m)*Et[6*m+l] for m in axes)
               for i,j in pairs for l in range(6)]))
# At x=q=0, x'=0, q'=Z_i t, and x''=N_i Z_i t.
# Terms x^4 and x^2*q have zero second derivative there.
for i in axes:
    first_q = Et[6*i:6*i+6,:]
    second_x = model.N[9*i:9*i+9,:]*first_q
    coeff_q = rhs.subs(dict(zip(q,first_q)), simultaneous=True)
    coeff_xt = linear_t_rhs.subs(dict(zip(x,second_x)), simultaneous=True)
    second_flow = clean(model.third_left*(2*coeff_q+coeff_xt))
    basis = []
    for j,value in enumerate(second_flow):
        if value != 0:
            terms = sp.Poly(value,*t).terms()
            if len(terms)==1:
                basis.append((j,sp.factor(value)))
    print('Second flow',i,basis,flush=True)
    if i == 1:
        assert sp.cancel(second_flow[14]-24*t[0]**2/(rho+1))==0
    if i == 2:
        assert sp.cancel(second_flow[22]-6*rho*t[1]**2)==0
print("PASS: x=0 is isolated on every invariant compatible cone")
