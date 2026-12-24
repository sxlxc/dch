module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactLanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

variable {a b c d : Loc}

def seed (east : Bool) : Step R_tp 10 := .seqList [
  .read (high 6) 6 (port 1),.read (port 1) (Wing.link east) (port 1),
  .read (port 1) 2 (high 7),.copy (high (if east then 13 else 12)) (high 8),
  .copy (high (if east then 12 else 13)) (high 9),.clear (high 15)]

def startScan (east : Bool) : Machine :=
  .seq (port 27) ((seed east).toRoutine (port 27)) (scan east)

def Bracket (s : State) (east : Bool) (a c d : Loc) :=
  bankRegs s 6 = .ptr a.cache ∧ bankRegs s (if east then 13 else 12) = .ptr c.cache ∧
  bankRegs s (if east then 12 else 13) = .ptr d.cache

theorem seed_runs (cur : Bracket s east a c d) (link : DirectLink f east a b)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, ((seed east).toRoutine (port 27)).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      At t ⟨a,b,c,d⟩ := by
  obtain ⟨ca,ra,rb,lk,addr,rd,nxt,read,cache⟩ := link
  obtain ⟨p,l,r⟩ := cur
  let t := (((((s.put (port 1) (.ptr a.addr)).put (port 1) (.ptr b.addr)).put
    (high 7) (.ptr b.cache)).put (high 8) (.ptr c.cache)).put
    (high 9) (.ptr d.cache)).put (high 15) .nil
  have ev : (seed east).exec s = some t := by
    cases east <;>
      simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
        [seed,Step.seqList,Step.exec,Store.put,t,high,bankRegs,Fusion.reg_saved] at p l r ⊢ <;>
      simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
        [p,l,r,sub _ _ lk,addr,sub _ _ rd,nxt,sub _ _ read,cache]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_⟩
  simp (disch := first | apply Fusion.slots_ne;decide | exact apart _ _)
    [At,Exact.Query.loaded,t,high,bankRegs,Fusion.reg_saved,Store.put] at p ⊢
  exact p

variable {S U : Finset Point} {xs ys : List Loc} {x y : ℝ}
  {loc out : Point → Loc} {w z p r : Point}

theorem Sweep.start (geom : Sweep f east τ xs ys (roofAt east S) (roofAt east U)
      (axis east x) (axis east y))
    (top : Road true f east τ xs S loc) (bot : Road false f east τ ys U out)
    (ab : Starts east S x w z) (cd : Starts east U x p r)
    (span : InnerSpan (UpperChain S) y) (span' : InnerSpan (UpperChain U) y)
    (one : ∀ z ∈ upperVertices S, z.1 ≠ y) (two : ∀ z ∈ upperVertices U, z.1 ≠ y)
    (cur : Bracket s east (loc w) (out p) (out r)) (inc : CertRefine.Seed.Contains f s.heap) :
    ∃ t l r u v, (startScan east).Runs s t (12+Limit east S U x y) s.size ∧
      Hardware.Audited (startScan east) s t (12+Limit east S U x y) s.size ∧
      t.heap = s.heap ∧ Through east S y l r ∧ Through east U y u v ∧
      At t ⟨loc l,loc r,out u,out v⟩ := by
  obtain ⟨k,prep,hp,at_⟩ := seed_runs cur (top.step _ _ ab.1) inc
  obtain ⟨t,l,r,u,v,go,_,same,one,two,done,_⟩ := geom.search top bot ab cd span span' one two
    at_ (by rw [hp];exact inc)
  have run := (Routine.seq_runs (port 27) prep go).mono le_rfl (max_le le_rfl prep.output_size)
  exact ⟨t,l,r,u,v,run,Hardware.audited run,same.trans hp,one,two,done⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
