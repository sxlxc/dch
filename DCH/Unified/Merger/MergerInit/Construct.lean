module

public import DCH.Unified.Merger.MergerInit.Families
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Family

abbrev Total := BothRegs + Size
def connect : List (Connect.Link BothRegs Size) :=
  [(bothRoot,lo v0),(bothRoot,hi v0),(leftHead,lo b0),(rightHead,hi b0)]

def program := Connect.link bothDirections routine (lo v0) connect

def LBand := Fin.castAdd Size leftHead
def RBand := Fin.castAdd Size rightHead
def LMarkers := Fin.castAdd Size leftMarkers
def RMarkers := Fin.castAdd Size rightMarkers
def LCut := Banks.right BothRegs Size (lo cut)
def RCut := Banks.right BothRegs Size (hi cut)
def allSlots := rightSlots BothRegs slots ++ leftSlots Size bothSlots

structure Products (I : Inputs) (s : Store Total 10) (base : Rows 10) : Prop where
  piles : Piles base s.heap (heads s.reg allSlots)
  westBands : Gaps.Records s.heap (s.reg LBand) (initialBands I false)
  eastBands : Gaps.Records s.heap (s.reg RBand) (initialBands I true)
  westCuts : CutRows s.heap (s.reg LCut) (cuts I false)
  eastCuts : CutRows s.heap (s.reg RCut) (cuts I true)
  westMarkers : Selection.Candidates s.heap (s.reg LMarkers) (Ray.stream I false)
  eastMarkers : Selection.Candidates s.heap (s.reg RMarkers) (Ray.stream I true)
  geometry : Geometry I

private theorem ports (a : Fin BothRegs → Word) (b : Fin Size → Word) :
    let c := Connect.load a b connect
    c (lo v0) = a bothRoot ∧ c (hi v0) = a bothRoot ∧
      c (lo b0) = a leftHead ∧ c (hi b0) = a rightHead := by
  have cross (i j : Fin Renew.Regs) : lo i ≠ hi j := by
    intro e;have z := congrArg Fin.val e
    change i.val = Renew.Regs+j.val at z;omega
  have a₁ : lo v0 ≠ lo b0 := by decide
  have a₂ : hi v0 ≠ hi b0 := fun e => (show v0 ≠ b0 by decide) ((Banks.right _ _).injective e)
  simp [Connect.load,connect,cross,a₁,a₂,Ne.symm (cross _ _)]

private theorem bound (a b n : ℕ) (pos : 0 < n) :
    a*n+1+(2*4+1+b*n) ≤ (a+b+10)*n := by rw [Nat.add_mul,Nat.add_mul];omega

private theorem combine {v : Store BothRegs 10} {t : Bank} {f : Rows 10} {I : Inputs}
    (piles : Piles f v.heap (heads v.reg bothSlots))
    (l : Gaps.Records v.heap (v.reg leftHead) (initialBands I false))
    (r : Gaps.Records v.heap (v.reg rightHead) (initialBands I true))
    (ml : Selection.Candidates v.heap (v.reg leftMarkers) (Ray.stream I false))
    (mr : Selection.Candidates v.heap (v.reg rightMarkers) (Ray.stream I true))
    (st : Piles v.heap t.heap (heads t.reg slots))
    (lc : CutRows t.heap (t.reg (lo cut)) (cuts I false))
    (rc : CutRows t.heap (t.reg (hi cut)) (cuts I true)) (g : Geometry I) :
    Products I (Banks.store v.reg t.reg t.heap) f := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,g⟩
  · change Piles f t.heap (heads (Banks.store v.reg t.reg t.heap).reg (rightSlots BothRegs slots) ++
      heads (Banks.store v.reg t.reg t.heap).reg (leftSlots Size bothSlots))
    rw [heads_right,heads_left];exact st.append piles
  · rw [LBand,Banks.left_reg];exact l.mono st.inc
  · rw [RBand,Banks.left_reg];exact r.mono st.inc
  · rw [LCut,Banks.right_reg];exact lc
  · rw [RCut,Banks.right_reg];exact rc
  · rw [LMarkers,Banks.left_reg];exact candidates_mono ml st.inc
  rw [RMarkers,Banks.left_reg];exact candidates_mono mr st.inc

private theorem space (s v n : ℕ) (a : v ≤ s+88*n) :
    max (s+88*n) (max v (v+320*n)) ≤ s+408*n := by omega

private theorem handoff {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (v : Store BothRegs 10) (b : Fin Size → Word) (leg : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base v.heap)
    (root' : v.reg bothRoot = .ptr root)
    (l : Gaps.Records v.heap (v.reg leftHead) (initialBands I false))
    (r : Gaps.Records v.heap (v.reg rightHead) (initialBands I true))
    (ml : Selection.Candidates v.heap (v.reg leftMarkers) (Ray.stream I false))
    (mr : Selection.Candidates v.heap (v.reg rightMarkers) (Ray.stream I true))
    {f : Rows 10} (piles : Piles f v.heap (heads v.reg bothSlots)) :
    let n := 1+I.left.length+I.right.length
    ∃ t, routine.Runs ⟨Connect.load v.reg b connect,v.heap⟩ t
        ((82*Renew.localRate+13)*n) (v.size+320*n) ∧
      Products I (Banks.store v.reg t.reg t.heap) f := by
  let w : Bank := ⟨Connect.load v.reg b connect,v.heap⟩
  obtain ⟨x,y,a,c⟩ := ports v.reg b
  have bv : w.reg (lo b0) = v.reg leftHead := a
  have cv : w.reg (hi b0) = v.reg rightHead := c
  obtain ⟨t,two,st,lc,rc,g⟩ := routine_runs w leg src inc
    (x.trans root') (y.trans root') (by rw [bv];exact l) (by rw [cv];exact r)
  exact ⟨t,two,combine (v:=v) (t:=t) piles l r ml mr st lc rc g⟩

private theorem bind {m n : ℕ} {s : Store (m+n) 10} {p : Routine m 10} {q : Routine n 10}
    (g : Fin n) (xs : List (Connect.Link m n)) (e : xs.length = 4)
    (R : Store (m+n) 10 → Prop) (a b k : ℕ) (pos : 0 < k)
    (v : Store m 10) (t : Store n 10)
    (one : p.Runs s.base v (a*k) (s.size+88*k))
    (two : q.Runs ⟨Connect.load v.reg s.extra xs,v.heap⟩ t (b*k) (v.size+320*k))
    (res : R (Banks.store v.reg t.reg t.heap)) :
    ∃ t, (Connect.link p q g xs).Runs s t ((a+b+10)*k) (s.size+408*k) ∧ R t := by
  have run := Connect.link_runs (b:=s.extra) g xs one two
  rw [show Banks.store (s.base (R:=m) (K:=n)).reg s.extra s.base.heap = s from Store.extend_base s,e] at run
  exact ⟨_,run.mono (bound a b _ pos) (space s.size v.size _ one.output_size),res⟩

private theorem base_heap {m n : ℕ} (s : Store (m+n) 10) : (s.base (R:=m) (K:=n)).heap = s.heap := rfl
private theorem base_reg {m n : ℕ} (s : Store (m+n) 10) (i : Fin m) :
    (s.base (R:=m) (K:=n)).reg i = s.reg (Fin.castAdd n i) := rfl

private theorem connect_len : connect.length = 4 := rfl
private theorem prog_eq : program = Connect.link bothDirections routine (lo v0) connect := rfl
private theorem finish (s : Store Total 10) (I : Inputs) (v : Store BothRegs 10) (t : Bank)
    (n : ℕ) (pos : 0 < n)
    (one : bothDirections.Runs s.base v ((2*dirRate+3)*n) (s.size+88*n))
    (two : routine.Runs ⟨Connect.load v.reg s.extra connect,v.heap⟩ t
      ((82*Renew.localRate+13)*n) (v.size+320*n))
    (prod : Products I (Banks.store v.reg t.reg t.heap) s.heap) :
    ∃ t, program.Runs s t (((2*dirRate+3)+(82*Renew.localRate+13)+10)*n) (s.size+408*n) ∧ Products I t s.heap := by
  rw [prog_eq]
  exact bind (m:=BothRegs) (n:=Size) (p:=bothDirections) (q:=routine) (s:=s) (lo v0) connect connect_len
    (fun t => Products I t s.heap) (2*dirRate+3) (82*Renew.localRate+13) n pos v t one two prod

theorem program_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (s : Store Total 10) (leg : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base s.heap)
    (ptr : s.reg (Fin.castAdd Size bothRoot) = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, program.Runs s t (((2*dirRate+3)+(82*Renew.localRate+13)+10)*n) (s.size+408*n) ∧ Products I t s.heap := by
  let u := s.base (R:=BothRegs) (K:=Size)
  let b := s.extra (R:=BothRegs) (K:=Size)
  have heap : u.heap = s.heap := base_heap s
  have size : u.size = s.size := congrArg (fun g : Rows 10 => g.keys.card) heap
  have pin : u.reg bothRoot = .ptr root := (base_reg s bothRoot).trans ptr
  obtain ⟨v,one,piles,root',l,r,ml,mr⟩ := bothDirections_runs u leg src (by rw [heap];exact inc) pin
  rw [size] at one
  rw [heap] at piles
  obtain ⟨t,two,prod⟩ := handoff v b leg src (fun _ _ lk => piles.inc _ _ (inc _ _ lk)) root' l r ml mr piles
  exact finish s I v t _ (by omega) one two prod

end Family

end DCH.Unified.Merger.MergerInit
