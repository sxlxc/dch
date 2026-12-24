module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenEligible
import Mathlib.Tactic

/-! Loading the endpoint addresses of two successive blocks for a constant-time splice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

variable {ls le lm rs re rm : List SiteData}

open BackPrep (Source)
variable {M : ℕ} {a b : Fin M → Word}

structure Ports (M : ℕ) where
  eFirst : Fin M
  eLast : Fin M
  sFirst : Fin M
  sLast : Fin M

namespace Ports
structure Reads (p : Ports M) (a : Fin M → Word) (e s : List SiteData) : Prop where
  first : a p.eFirst = beginAt e
  last : a p.eLast = endAt e
  front : a p.sFirst = beginAt s
  back : a p.sLast = endAt s

def map {N} (f : Fin M → Fin N) (p : Ports M) : Ports N :=
  ⟨f p.eFirst,f p.eLast,f p.sFirst,f p.sLast⟩

variable {p₀ p₁ p₂ : Ports M} {N : ℕ} {c : Fin N → Word} {e : Fin M → Fin N}

theorem Reads.pull (x : Reads p₀ a le lm) (same : c ∘ e = a) : Reads (p₀.map e) c le lm :=
  ⟨(congrFun same _).trans x.first,(congrFun same _).trans x.last,
    (congrFun same _).trans x.front,(congrFun same _).trans x.back⟩

def raw (first last : Fin M) : Ports M := ⟨first,last,first,last⟩
def linked (M : ℕ) : Ports (M+16) := map (Fin.natAdd M)
  ⟨Fin.castAdd 8 (0 : Fin 8),Fin.castAdd 8 (3 : Fin 8),Banks.right 8 8 0,Banks.right 8 8 3⟩

def args (l r : Ports M) : Fin 16 → Source M :=
  Fin.addCases (m:=8) (n:=8)
    ![.copy l.eFirst,.copy l.eLast,.copy r.eFirst,.copy r.eLast,.nil,.nil,.nil,.nil]
    ![.copy l.sFirst,.copy l.sLast,.copy r.sFirst,.copy r.sLast,.nil,.nil,.nil,.nil]

def connect (i : Fin M) (l r : Ports M) : Routine (M+16) 10 :=
  Block.stage i (args l r) WingChain.connect

theorem launch (l : Reads p₁ a le lm) (r : Reads p₂ a re rm) :
    (⟨Dock.data (args p₁ p₂) a,h⟩ : Store 16 10) = plugs le re lm rm h := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext k
  refine Fin.addCases (m:=8) (n:=8) (fun j => ?_) (fun j => ?_) k
  · simp only [Dock.data,args,Fin.addCases_left]
    fin_cases j <;> simp [values,Source.value,l.first,l.last,r.first,r.last]
  simp only [Dock.data,args,Fin.addCases_right]
  fin_cases j <;> simp [values,Source.value,l.front,l.back,r.front,r.back]

variable {nil_ : Fin M}

theorem run (l : Reads p₁ a le lm) (r : Reads p₂ a re rm)
    (left : Book h ls le lm) (right : Book h rs re rm) (empty : ls = [] ∨ rs = [])
    (nd : (((ls ++ rs) ++ (le ++ re)).flatMap SiteData.ids).Nodup)
    (zero : a nil_ = .nil) (blank : Fin 16 → Word) :
    ∃ t, (connect nil_ p₁ p₂).Runs (Banks.store a blank h) t (Dock.cost nil_ (args p₁ p₂) + 1 + 11) h.keys.card ∧
      t.reg ∘ Fin.castAdd 16 = a ∧ Reads (linked M) t.reg (le ++ re) (lm ++ rm) ∧
      Joined h t.heap (ls ++ rs) (le ++ re) (lm ++ rm) := by
  obtain ⟨t,go,res⟩ := connect_runs left right empty nd

  rw [←launch l r] at go
  have call := Block.stage_runs _ _ _ blank zero go
  refine ⟨_,call.mono le_rfl (max_le le_rfl le_rfl),funext fun i => Banks.left_reg ..,
    ⟨(Banks.right_reg ..).trans res.eFirst,(Banks.right_reg ..).trans res.eLast,
     (Banks.right_reg ..).trans res.mixFirst,(Banks.right_reg ..).trans res.mixLast⟩,res.toJoined⟩

end Ports
end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
