module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenToll
import Mathlib.Tactic

/-! Join any two disjoint replacements in their desired order. -/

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

variable {M : ℕ} {a : Fin M → Word} {p₁ p₂ : Ports M} {nil_ : Fin M}
  {old other : List ℕ} {k : Heap}


theorem Ports.fee (nil_ : Fin M) (l r : Ports M) : Dock.cost nil_ (Ports.args l r) = 31 := by
  apply Mount.toll
  intro i
  refine Fin.addCases (m:=8) (n:=8) (fun j => ?_) (fun j => ?_) i
  · simp only [args,Fin.addCases_left]
    fin_cases j <;> simp
  simp only [args,Fin.addCases_right]
  fin_cases j <;> simp

structure BlockRows (h g : Heap) (old : List ℕ) (sta edit mix : List SiteData) : Prop where
  swap : Swap h g old ((sta ++ edit).flatMap SiteData.ids)
  book : Book g sta edit mix

theorem BlockRows.pair (l : BlockRows h f old ls le lm) (r : BlockRows f g other rs re rm)
    (off : List.Disjoint old other) (live : ∀ i ∈ other, i ∈ h) :
    (Swap h g (old ++ other) (((ls ++ rs) ++ (le ++ re)).flatMap SiteData.ids) ∧
      Book g ls le lm) := by
  obtain ⟨swap,same⟩ := l.swap.together r.swap off live
  refine ⟨swap.perm (.refl _) ?_,l.book.move same⟩
  simp only [List.flatMap_append]
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁:=le.flatMap SiteData.ids) (l₂:=rs.flatMap SiteData.ids)).append_right
      (re.flatMap SiteData.ids) |>.append_left (ls.flatMap SiteData.ids))

theorem BlockRows.swap_old (l : BlockRows h f old ls le lm) (pr : old.Perm other) :
    BlockRows h f other ls le lm := ⟨l.swap.perm pr (.refl _),l.book⟩

theorem BlockRows.merge (l : BlockRows h f old ls le lm) (r : BlockRows f g other rs re rm)
    (off : List.Disjoint old other) (live : ∀ i ∈ other, i ∈ h)
    (left : p₁.Reads a le lm) (right : p₂.Reads a re rm) (empty : ls = [] ∨ rs = [])
    (zero : a nil_ = .nil) (blank : Fin 16 → Word) :
    ∃ t, (Ports.connect nil_ p₁ p₂).Runs (Banks.store a blank g) t 43 g.keys.card ∧
      t.reg ∘ Fin.castAdd 16 = a ∧ (Ports.linked M).Reads t.reg (le ++ re) (lm ++ rm) ∧
      BlockRows h t.heap (old ++ other) (ls ++ rs) (le ++ re) (lm ++ rm) := by
  obtain ⟨swap,book⟩ := l.pair r off live
  obtain ⟨t,go,keep,out,d⟩ := Ports.run left right book r.book empty
    swap.choose_spec.2.unique zero blank
  rw [Ports.fee] at go
  exact ⟨t,go,keep,out,swap.stitch d,d.book⟩

theorem BlockRows.before (l : BlockRows h f old ls le lm) (r : BlockRows f g other rs re rm)
    (off : List.Disjoint old other) (live : ∀ i ∈ other, i ∈ h)
    (left : p₁.Reads a le lm) (right : p₂.Reads a re rm) (empty : ls = [] ∨ rs = [])
    (zero : a nil_ = .nil) (blank : Fin 16 → Word) :
    ∃ t, (Ports.connect nil_ p₂ p₁).Runs (Banks.store a blank g) t 43 g.keys.card ∧
      t.reg ∘ Fin.castAdd 16 = a ∧ (Ports.linked M).Reads t.reg (re ++ le) (rm ++ lm) ∧
      BlockRows h t.heap (old ++ other) (rs ++ ls) (re ++ le) (rm ++ lm) := by

  obtain ⟨swap,book⟩ := l.pair r off live
  have eq : (((ls ++ rs) ++ (le ++ re)).flatMap SiteData.ids).Perm
      (((rs ++ ls) ++ (re ++ le)).flatMap SiteData.ids) :=
    (List.perm_append_comm.append List.perm_append_comm).flatMap_right _
  have rev := swap.perm (.refl _) eq
  obtain ⟨t,go,keep,out,d⟩ := Ports.run right left r.book book empty.symm
    rev.choose_spec.2.unique zero blank
  rw [Ports.fee] at go
  exact ⟨t,go,keep,out,rev.stitch d,d.book⟩

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
