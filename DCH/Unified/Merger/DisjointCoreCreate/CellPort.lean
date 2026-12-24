module
public import DCH.Unified.Merger.DisjointCoreCreate.BackPayload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge SymbolicCreate Archive Anchors Back MergerBands.Gaps
namespace Cell

abbrev State := Store 38 10
abbrev Code := Routine 38 10
def localRegs (s : State) : Mem := s.base (R:=16) (K:=22)
def lower (s : State) : Wide := s.base (R:=35) (K:=3)
def beginCell : Step 38 10 := .seqList [.copy 0 34,.copy 35 0,.copy 36 2,.copy 37 21]
def middle : Step 38 10 := .seqList [.copy 1 16,.copy 3 17,.copy 4 18,.copy 5 19,
  .copy 6 23,.copy 22 1,.copy 10 25,.copy 11 26]
def arrange : Step 38 10 := .seqList [.copy 0 35,.copy 2 36,.copy 1 0,.copy 3 1,
  .copy 4 2,.copy 5 20,.copy 6 22,.const 0 24]

def load (hi : Bool) : Code := (resolve hi).bank 22
def prepare : Code := .seq 8 (beginCell.toRoutine 8) (.seq 8 (load true)
  (.seq 8 (middle.toRoutine 8) (.seq 8 (load false) (arrange.toRoutine 8))))

variable {s : State} {x : Data} {I J : Inputs} {t : Params} {d : Bool} {z : SymX}
  {n : ℕ} {h : Heap}

theorem load_runs (src : Sources I x) (pr : Projection x I J t) (lane_ : ∀ b, Lane x s.heap b)
    (a : Tracks t x d (s.reg 0) (s.reg 2) (z.evalX t) n)
    (ok : Located (x.lane d) (x.lane (!d)) z) (hi : Bool)
    (col : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg 1) z) :
    ∃ u out p m, (load hi).Runs s u (28*(n-m)+98) s.size ∧ u.heap = s.heap ∧
      Spec I x d hi z out p ∧ Tracks t x d (u.reg 0) (u.reg 2) (z.evalX t) m ∧ m ≤ n ∧
      u.reg 1 = .ptr out.vertex.addr ∧ u.reg 3 = .ptr out.a.addr ∧ u.reg 4 = .ptr out.b.addr ∧
      u.reg 5 = .ptr p.addr ∧ u.reg 6 = .scalar out.kind.code ∧
      u.reg 10 = optPtr (out.hitA.map Loc.cache) ∧ u.reg 11 = optPtr (out.hitB.map Loc.cache) ∧
      ∀ i : Fin 22, u.reg (Fin.natAdd 16 i) = s.reg (Fin.natAdd 16 i) := by
  obtain ⟨u,out,p,m,go,hp,f,c,l,j,k,y,v,w,hx,hy⟩ := Back.locate (s:=localRegs s) pr src lane_ a ok hi col
  have run := (resolve hi).bank_runs (s.extra (R:=16) (K:=22)) go
  rw [localRegs,Store.extend_base] at run
  refine ⟨_,out,p,m,run,hp,f,?_,l,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact c
  · exact j
  · exact k
  · exact y
  · exact v
  · exact w
  · exact hx
  · exact hy
  intro i;simp [Store.extend,Store.extra]

theorem ready {a : EndSpec} (lane_ : ∀ b, Lane x h b) (m : a.on x) : a.ready h := by
  have get (v : Loc) (n : v ∈ x.all) : cacheLink h v := by
    have show_ {b} (n : v ∈ x.lane b) : cacheLink h v := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
      obtain ⟨_,_,_,_,_,_,lk⟩ := (lane_ b).cells _ hi
      exact ⟨_,lk,rfl⟩
    exact (List.mem_append.mp n).elim (show_ (b:=false)) (show_ (b:=true))
  exact ⟨get _ m.1,get _ m.2.1,get _ m.2.2.1⟩

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
