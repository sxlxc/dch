module

public import DCH.Merger.Machine.BridgeRequestQueue

/-! Homogeneous certificate columns. The denominator lives in field
seven and is strictly positive. Two cross products compare columns
without dividing, including unrelated encodings of the same column. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

abbrev Row := Incidence.Cell

def Column (h : Storage) (r : Row) :=
  ∃ d : ℝ, 0<d ∧ read h r.1 0=some (.scalar (r.2*d)) ∧ read h r.1 7=some (.scalar d)

def Stream (h : Storage) : List Row → Prop
  | [] => True
  | x::xs => Column h x ∧ read h x.1 1=some (Incidence.head xs) ∧ Stream h xs

theorem Stream.copy {h k : Storage} {xs : List Row}
    (same : ∀ a f, f≠4 → read k a f=read h a f) (stream : Stream h xs) : Stream k xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨d,pos,num,den⟩,next,tail⟩ := stream
    exact ⟨⟨d,pos,(same _ 0 (by decide)).trans num,(same _ 7 (by decide)).trans den⟩,
      (same _ 1 (by decide)).trans next,ih tail⟩

theorem Stream.column {h : Storage} {xs : List Row} (stream : Stream h xs) {x} (mem : x∈xs) : Column h x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih => rcases List.mem_cons.mp mem with rfl|m; exact stream.1; exact ih stream.2.2 m

theorem Column.unique {h : Storage} {x y : Row} (a : Column h x) (b : Column h y) (same : x.1=y.1) : x.2=y.2 := by
  obtain ⟨d,pos,num,den⟩ := a
  obtain ⟨e,_,num',den'⟩ := b
  rw [same,den'] at den
  obtain rfl : e=d := by simpa using den
  rw [same,num'] at num
  exact mul_right_cancel₀ pos.ne' (by simpa using num.symm)

def compare (other : Reg) : Code :=
  .seq (load other 7 18) <| .seq (load 36 0 30) <| .seq (assign (.arithmetic .mul 30 18 30)) <|
  .seq (load other 0 31) <| .seq (load 36 7 18) (assign (.arithmetic .mul 31 18 31))

private theorem mul_exec (s : Mem) (x y dst : Reg) {a b : ℝ}
    (l : s.reg x=.scalar a) (r : s.reg y=.scalar b) :
    (assign (.arithmetic .mul x y dst) : Code).exec s = some (s.put dst (.scalar (a*b))) := by
  simp [assign,Script.exec,Atom.exec,Assignment.eval,l,r,Arithmetic.eval]

theorem compare_exec {s : Mem} (other : Reg) (o18 : other≠18) (o30 : other≠30) {x y}
    (a : Column s.heap x) (b : Column s.heap y) (xp : s.reg 36=.ptr x.1) (yp : s.reg other=.ptr y.1) :
    ∃ t d, (compare other).exec s=some t ∧ t.heap=s.heap ∧ 0<d ∧
      t.reg 30=.scalar (x.2*d) ∧ t.reg 31=.scalar (y.2*d) ∧
      ∀ k : Reg, k≠18 → k≠30 → k≠31 → t.reg k=s.reg k := by
  obtain ⟨dx,px,vx,wx⟩ := a
  obtain ⟨dy,py,vy,wy⟩ := b
  let s1 := s.put 18 (.scalar dy)
  let s2 := s1.put 30 (.scalar (x.2*dx))
  let s3 := s2.put 30 (.scalar (x.2*dx*dy))
  let s4 := s3.put 31 (.scalar (y.2*dy))
  let s5 := s4.put 18 (.scalar dx)
  let t := s5.put 31 (.scalar (y.2*dy*dx))
  have h1 : (load other 7 18 : Code).exec s=some s1 := read_exec yp wy
  have h2 : (load 36 0 30 : Code).exec s1=some s2 := read_exec (s:=s1) xp vx
  have h3 : (assign (.arithmetic .mul 30 18 30) : Code).exec s2=some s3 := mul_exec s2 _ _ _ rfl rfl
  have h4 : (load other 0 31 : Code).exec s3=some s4 := read_exec (s:=s3) (by simpa [s3,s2,s1,Store.put,o18,o30] using yp) vy
  have h5 : (load 36 7 18 : Code).exec s4=some s5 := read_exec (s:=s4) xp wx
  have h6 : (assign (.arithmetic .mul 31 18 31) : Code).exec s5=some t := mul_exec s5 _ _ _ rfl rfl
  exact ⟨t,dx*dy,by simp [compare,Script.exec,h1,h2,h3,h4,h5,h6],rfl,mul_pos px py,
    by simp [t,s5,s4,s3,Store.put,mul_assoc],
    by simp [t,Store.put,mul_left_comm,mul_comm],
    fun k u v w => by simp [t,s5,s4,s3,s2,s1,Store.put,u,v,w]⟩

end DCH.Merger.Physical.BridgeCode.CertificateDifference
