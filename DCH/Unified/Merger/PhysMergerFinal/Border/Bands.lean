module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Certified
public import DCH.Merger.ReverseJobOrder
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

theorem real (geo : Exchange.Geometry S T H G')
    (op : Opposite (K:=H) tab bands) (tile : SiteBand.Tiling (discretize S G') α β bands)
    (mem : m₀ ∈ op.blocks) : Seeding.columns m₀ ∈ bandsST := by
  obtain ⟨c,d,hit,l,r⟩ := coface op mem
  have width := (tile.restrictions _ hit).2.2.1
  change c.point.1 < d.point.1 at width
  rw [←l,←r] at width
  have zone := domain geo.gp geo.dis geo.front geo.back op mem tile
  exact band_of_below (show Strip m₀.a m₀.b c d from ⟨geo,l.symm,r.symm,width⟩)
    (raw_above zone.model zone.above)

theorem block_or_normal (op : Opposite (K:=H) tab bands) {v : SiteBand T S G'}
    (hit : v ∈ bands) :
    (∃ a b, v = .ordinary (.normal a b)) ∨
      ∃ w ∈ op.blocks, v.lo = w.a.point.1 ∧ v.hi = w.b.point.1 := by
  induction op with
  | done => cases hit
  | forward p q tail ih =>
    rcases List.mem_cons.mp hit with eq|m
    · exact .inl ⟨p,q,eq⟩
    exact ih m
  | reverse a b c d l r cs tail ih =>
    rcases List.mem_cons.mp hit with rfl|m
    · exact .inr ⟨⟨c,d,cs⟩,List.mem_cons_self,congrArg Prod.fst l.symm,congrArg Prod.fst r.symm⟩
    rcases ih m with ok|⟨w,mw,eq⟩
    · exact .inl ok
    exact .inr ⟨w,List.mem_cons_of_mem _ mw,eq⟩

theorem unique_overlap {bs : List ColumnBand} {x y : ColumnBand} {z : ℝ}
    (ord : bs.Pairwise (fun p q => p.2 ≤ q.1))
    (mx : x ∈ bs) (my : y ∈ bs) (hx : z ∈ Ioo x.1 x.2) (hy : z ∈ Icc y.1 y.2) :
    y = x := by
  induction bs with
  | nil => cases mx
  | cons a bs ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp mx with rfl|m <;> rcases List.mem_cons.mp my with eq|n
    · exact eq
    · exact (hx.2.not_ge ((front _ n).trans hy.1)).elim
    · subst a
      exact (hx.1.not_ge (hy.2.trans (front _ m))).elim
    exact ih tail m n

end DCH.Unified.Merger.PhysMergerFinal.Border
