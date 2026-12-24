module
public import DCH.Unified.Merger.DisjointCoreCreate.FindMachine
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

open Bands Archive Bridge
namespace Find

def search : Bands.Code := call machine 14 10

variable {x : Data} {s : Bank} {p q a u v b : Loc} {n : ℕ}

theorem search_runs (ls : ∀ b, Lane x s.heap b) (inc : x.hull ⊆ x.all) (trace : Plan x p q n)
    (left : (small s).reg 14 = .ptr p.addr) (right : (small s).reg 10 = .ptr q.addr) :
    ∃ t a y v c, search.Runs s t (rate*(n+2)+4) s.size ∧ t.heap = s.heap ∧
      Partner x p q a y v c ∧ Hit (scratch t) a y v c ∧
      ∀ i, Bands.slot t i = Bands.slot s i := by
  let done_ := fun t : Mem => t.heap = s.heap ∧ ∃ a y v c, Partner x p q a y v c ∧ Hit t a y v c
  have act (w : Mem) (hp : w.heap = s.heap) (l : w.reg 0 = Bands.slot s 14)
      (h : w.reg 1 = Bands.slot s 10) :
      ∃ y, Run machine w y (rate*(n+2)) s.size ∧ done_ y := by
    obtain ⟨t,a,y,v,c,go,eq,out⟩ :=
      machine_runs (s:=w) (by rw [hp];exact ls) inc trace (l.trans left) (h.trans right)
    have sz : w.size = s.size := by rw [Store.size,hp];rfl
    exact ⟨_,go.mono le_rfl sz.le,eq.trans hp,_,_,_,_,out⟩
  obtain ⟨t,go,⟨eq,a,y,v,c,h,j⟩,keep⟩ := call_runs (Post:=done_) le_rfl act
  exact ⟨t,a,y,v,c,go,eq,h,j,keep⟩

def slots : Fin 51 ↪ Fin R_core := Fin.castLEEmb (by unfold R_core;have := Cell.room;omega)
abbrev Frame := Store 51 10
def block (s : Frame) : Wide := RegisterMap.gather (Fin.natAddEmb 16) s
def lane (d : Bool) : Fin 51 := if d then 5 else 4

def prepare (d : Bool) : Step 51 10 := .seqList [.copy 14 32,.copy 10 33,.copy 23 34,
  .copy 25 35,.copy 24 36,.copy 26 37,.copy (lane d) 38]

def pushOwner (d : Bool) : Routine 51 10 := .seq 8 ((prepare d).toRoutine 8)
  (.seq 8 (RegisterMap.program (makeOwner d) (Fin.natAddEmb 16)) (rCopy 16 (lane d)))

theorem Read.node {h : Heap} (a : Read h v) : nodeLink h v := by
  obtain ⟨_,l,_,i⟩ := a.loc;exact ⟨_,l,i⟩

theorem Read.ptr {h : Heap} (a : Read h v) : cacheLink h v := by
  obtain ⟨_,l,i,_⟩ := a.loc;exact ⟨_,l,i⟩

end Find
end DCH.Unified.Merger.DisjointCoreCreate
