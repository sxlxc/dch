module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Complete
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

theorem order_eq {l r : List ColumnBand} (lhs : l.Pairwise (fun a b => a.2 ≤ b.1))
    (rhs : r.Pairwise (fun a b => a.2 ≤ b.1)) (mem : ∀ a, a ∈ l ↔ a ∈ r)
    (width : ∀ a ∈ r, a.1 < a.2) : l = r := by
  have left (a) (m : a ∈ l) := width a ((mem a).mp m)
  have one : l.Nodup := by
    apply lhs.imp_of_mem
    intro a b ma _ h eq
    subst b
    exact (left a ma).not_ge h
  have two : r.Nodup := by
    apply rhs.imp_of_mem
    intro a b ma _ h eq
    subst b
    exact (width a ma).not_ge h
  have perm := (List.perm_ext_iff_of_nodup one two).mpr mem
  refine perm.eq_of_pairwise ?_ lhs rhs
  intro x y mx my h k
  exact ((left x mx).not_ge (h.trans ((width y my).le.trans k))).elim

theorem columns_eq (geo : Exchange.Geometry S T H G')
    (archive : Historical.Sites table (.equality i₀) (.equality j₀))
    (op : Opposite (K:=H) tab archive.bands)
    (range : ∀ v : EdgeEquality S T H, v.point.1 ∈ Icc i₀.point.1 j₀.point.1) :
    op.blocks.map Seeding.columns = bandsST := by
  have ord := (ReverseJobs.blocks_layout archive op).1
  refine order_eq ?_ (realBands_order geo.gp geo.dis) ?_ ?_
  · exact List.pairwise_map.mpr ord
  · intro ab
    refine ⟨?_,complete geo range op archive.tiling⟩
    intro mem
    obtain ⟨m,hit,rfl⟩ := List.mem_map.mp mem
    exact real geo op archive.tiling hit
  rintro ⟨x,y⟩ mem
  exact (below_of_band geo mem).1

theorem certificate {A B : List Point} {a : A = UpperChain A.toFinset}
    (b : B = UpperChain B.toFinset)
    {i j : EdgeEquality B.toFinset A.toFinset G'}
    (geo : Exchange.Geometry A.toFinset B.toFinset H G')
    (archive : Historical.Sites (storedRows B b) (.equality i) (.equality j))
    (op : Opposite (K:=H) (storedRows A a) archive.bands)
    (range : ∀ v : EdgeEquality A.toFinset B.toFinset H, v.point.1 ∈ Icc i.point.1 j.point.1)
    (match_ : List.Forall₂ (History.Corresponds τ) (outside op) sites) :
    Certified τ A B H sites := by
  exact certify a ((columns_eq geo archive op range).trans (congrArg₂ realBands a.symm b.symm))
    (by rw [outside_blocks];exact match_)
    (fun z m => (domain geo.gp geo.dis geo.front geo.back op m archive.tiling).model)

end DCH.Unified.Merger.PhysMergerFinal.Border
