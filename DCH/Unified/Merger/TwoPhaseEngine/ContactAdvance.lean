module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPlain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Wing (Hop link target)
variable {a b : Loc}

def move (east : Bool) (i j : Fin 32) : Step R_tp 10 := .seqList [
  .copy (high i) (high j),.read (high i) 6 (port 1),.read (port 1) (Wing.link east) (port 1),
  .read (port 1) 2 (high i)]

theorem move_runs (i j : Fin 32) (ne : i ≠ j)
    (ptr : bankRegs s i = .ptr a.cache)
    (read : DirectLink f east a b) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, ((move east i j).toRoutine (port 27)).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      t.reg (port 14) = s.reg (port 14) ∧ bankRegs t i = .ptr b.cache ∧
      bankRegs t j = .ptr a.cache ∧
      ∀ k : Fin 32, k ≠ i → k ≠ j → bankRegs t k = bankRegs s k := by
  obtain ⟨ca,ra,rj,ha,addr,loc,nxt,rd,cache⟩ := read
  change s.reg (high i) = _ at ptr
  let t := (((s.put (high j) (.ptr a.cache)).put (port 1) (.ptr a.addr)).put
    (port 1) (.ptr b.addr)).put (high i) (.ptr b.cache)
  have ex : (move east i j).exec s = some t := by
    simp [move,Step.seqList,Step.exec,Store.put,t,ptr,sub _ _ ha,addr,sub _ _ loc,nxt,
      sub _ _ rd,cache,Exact.high_ne ne]
  have go : ((move east i j).toRoutine (port 27)).Runs s t 7 s.size := (Step.sound _ _ ex).1
  refine ⟨_,go.mono (by decide) le_rfl,rfl,?_,Function.update_self ..,?_,?_⟩
  · simp only [t,Store.put,Function.update_of_ne (show port 14 ≠ high i from (apart _ _).symm),
      Function.update_of_ne (show port 14 ≠ high j from (apart _ _).symm),
      Function.update_of_ne (show port 14 ≠ port 1 from Fusion.ports (by decide))]
  · change t.reg (high j) = _
    simp [t,Store.put,Exact.high_ne ne.symm,show high j ≠ port 1 from apart _ _]
  intro k l r
  change t.reg (high k) = _
  simp [t,Store.put,Exact.high_ne l,Exact.high_ne r,show high k ≠ port 1 from apart _ _];rfl

def advance (east pick : Bool) :=
  if pick then plain east else (move east 9 8).toRoutine (port 27)

def next (q : Exact.Query) (pick : Bool) (z : Loc) : Exact.Query :=
  if pick then ⟨q.b,z,q.c,q.d⟩ else ⟨q.a,q.b,q.d,z⟩

theorem advance_runs (cur : At s q) (sub : CertRefine.Seed.Contains f s.heap)
    (edge : Link pick f east (if pick then q.b else q.d) b) :
    ∃ t, (advance east pick).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      t.reg (port 14) = s.reg (port 14) ∧ At t (next q pick b) := by
  cases pick
  · obtain ⟨⟨x,y,z,w⟩,nil⟩ := cur
    obtain ⟨t,go,hp,bit,r,l,keep⟩ := move_runs 9 8 (by decide) w edge sub
    exact ⟨t,go,hp,bit,⟨(keep _ (by decide) (by decide)).trans x,
      (keep _ (by decide) (by decide)).trans y,l,r⟩,(keep _ (by decide) (by decide)).trans nil⟩
  exact plain_runs cur sub edge

end DCH.Unified.Merger.TwoPhaseEngine.Contact
