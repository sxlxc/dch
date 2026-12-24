module

public import DCH.Hull.ChartEpochTicketCostKeys
public import DCH.Hull.ChartEpochTicketBlank
import Mathlib.Tactic

/-! Reissuing the context of an old execution does not revise its cost. No past records or journal entries have to be kept by the program. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

open Sentinels.Symbolic.Support
open Buckets
variable {d : Config} {S : Set Point} {L : Set ℕ}


theorem Extension.spent (agree : Extension S L c d) (ok : mutable S L idx)
    (M : ℕ) (valid : ∀ cmd∈cs,addresses L cmd ∧ all (report S) cmd.reports) :
    invoice M c idx cs=invoice M d idx cs := by
  induction cs generalizing idx with
  | nil => rfl
  | cons cmd cs ih =>
    have ⟨inside,good⟩ := valid cmd List.mem_cons_self
    have ⟨step,more⟩ := call base agree.ex agree.decoder agree.tags c.exponent idx ok cmd inside good
    have next : advance c idx cmd=advance d idx cmd := by unfold advance;rw [←agree.height,step]
    have tail := ih (idx:=advance c idx cmd) more (fun x hx => valid x (.tail _ hx))
    rw [invoice,invoice,←next,tail]
    apply congrArg (·+_)
    cases cmd with
    | erase i => simp only [item,agree.height]
    | publish ids rs =>
      change Stream.cost M c.exponent rs.length (ids.length+Stream.count rs) (trials c idx ids rs).length=
        Stream.cost M d.exponent rs.length (ids.length+Stream.count rs) (trials d idx ids rs).length
      rw [agree.height,agree.trials_eq (rs:=rs) ok inside good]

def bookConfig (b : TicketBook) (j : ℕ) : Config :=
  {Bank.blank j with point:=b.decode,tag:=b.tag}

variable {b t : TicketBook} {U : Type} {F : ℕ→ℕ} {I : Instance U F}
  {s₀ : Dynamic hs I base b.decode b.tag j}
  {ps : List Point} {del w elapsed prim : ℕ} {events : List SecondaryCall}

theorem trace_addresses (history : SymbolicTrace s₀ idx ps del cs events w elapsed prim)
    (sub : (↑ps.toFinset : Set Point)⊆b.domain) :
    ∀cmd∈cs,addresses {i | i<b.next} cmd := by
  induction history with
  | start => simp
  | @add v idx ps d sc xs w elapsed prim prev p big room fresh tk ih =>
    have earlier : (↑ps.toFinset : Set Point)⊆b.domain := fun q h =>
      sub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)))
    intro cmd hc
    rcases List.mem_append.mp hc with h|h
    · exact ih earlier cmd h
    apply (v.outer.add_addressed (tag:=b.tag) (tag':=b.tag) p big room fresh ?_).2 cmd h
    intro q m
    refine ⟨rfl,(b.named (p:=q) ?_).1⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · exact sub (by simp)
    · exact earlier (prev.plain.live m)
  | @erase v idx ps d sc xs w elapsed prim prev i cell loc alive big mon ih =>
    intro cmd hc
    rcases List.mem_append.mp hc with h|h
    · exact ih sub cmd h
    exact (v.outer.erase_addressed (tag:=b.tag) (tag':=b.tag) i cell loc alive big mon
      (fun p m => ⟨rfl,(b.named (sub (prev.plain.live m))).1⟩)).2 cmd h

theorem reticket_invoice (history : SymbolicTrace s₀ idx ps del cs events w elapsed prim)
    (sub : (↑ps.toFinset : Set Point)⊆b.domain) (e : b.Extends t) (M : ℕ) :
    invoice M (bookConfig b j) (Sentinels.Symbolic.empty base) cs=
    invoice M (bookConfig t j) (Sentinels.Symbolic.empty base) cs := by
  have agree : Extension b.domain {i | i<b.next} (bookConfig b j) (bookConfig t j) :=
    ⟨rfl,fun p m => ⟨(e.tag p m).symm,(b.named m).1⟩,fun i m => (e.decode i m).symm⟩
  exact agree.spent (empty_scope base _ _) M (fun cmd mem =>
    ⟨trace_addresses history sub cmd mem,source_scope (history.source cmd mem) sub⟩)

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
