module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Columns
public import DCH.Merger.ExchangeTurn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


variable {G' : Finset Shortcut} {bands : List (SiteBand T S G')}
  {α β : ℝ} {m₀ : HeldSegment T H tab}


open Exchange Historical
variable {pieces : List (HeldSegment T H tab)} {sites : List SiteData}
  {cs : HeldSites tab p q}


open Seeding
local notation "bandsST" => realBands (UpperChain S) (UpperChain T)
variable {e f : EdgeEquality S T H} {i₀ j₀ : EdgeEquality T S G'}
  {table : CandidateTable T}

theorem pair_certified {A B : List Point} {ss us : List SiteData}
    (a : A = UpperChain A.toFinset) (b : B = UpperChain B.toFinset)
    {e f : EdgeEquality A.toFinset B.toFinset H} {i j : EdgeEquality B.toFinset A.toFinset G'}
    (strip : Strip e f i j)
    (range : ∀ v : EdgeEquality A.toFinset B.toFinset H, v.point.1 ∈ Icc e.point.1 f.point.1)
    (back : ∀ v : EdgeEquality B.toFinset A.toFinset G', v.point.1 ∈ Icc e.point.1 f.point.1)
    (archive : Historical.Sites (storedRows A a) (.equality e) (.equality f))
    (op : Opposite (K:=G') (storedRows B b) archive.bands)
    (one : List.Forall₂ (History.Corresponds τ) (Exchange.inside archive) ss)
    (two : List.Forall₂ (History.Corresponds τ) (outside op) us) :
    Certified τ A B H ss ∧ Certified τ B A G' us := by
  obtain ⟨rev,forward,swap⟩ := Exchange.turn strip.toGeometry archive op strip.lo strip.hi
  refine ⟨certificate b strip.toGeometry rev forward ?_ (by rw [swap.reverse];exact one),
    certificate a strip.flip.toGeometry archive op back two⟩
  intro v
  rw [strip.lo,strip.hi]
  exact range _

theorem row_table {A : List Point} (a : A = UpperChain S) :
    storedRows A a = storedRows (UpperChain S) rfl := by subst A;rfl

theorem pair_history {A B : List Point} {ss us : List SiteData}
    (a : A = UpperChain A.toFinset) (b : B = UpperChain B.toFinset)
    (w : History.Pair τ A.toFinset B.toFinset H G' ss us) :
    Certified τ A B H ss ∧ Certified τ B A G' us := by
  suffices ∀ X Y, storedRows A a = X → storedRows B b = Y →
      ∀ (archive : Historical.Sites X (.equality w.e) (.equality w.f))
        (op : Opposite (K:=G') Y archive.bands),
      List.Forall₂ (History.Corresponds τ) (Exchange.inside archive) ss →
      List.Forall₂ (History.Corresponds τ) (outside op) us →
      Certified τ A B H ss ∧ Certified τ B A G' us from
    this _ _ (row_table a) (row_table b) w.archive w.back w.ordinary w.opposite
  rintro X Y rfl rfl archive op one two
  exact pair_certified a b w.strip w.range w.reverseRange archive op one two

end DCH.Unified.Merger.PhysMergerFinal.Border
