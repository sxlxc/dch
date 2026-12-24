module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Bands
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

theorem gate_range (geo : Exchange.Geometry S T H G')
    (range : ∀ v : EdgeEquality S T H, v.point.1 ∈ Icc α β)
    (gate : Gate) (hit : gate ∈ gates (UpperChain S) (UpperChain T)) :
    gate.point.1 ∈ Icc α β := by
  obtain ⟨⟨x,eq⟩,_⟩ := gate_valid geo.gp geo.dis hit
  have mem : x.point ∈ upperHull T :=
    (front_unchanged (H:=∅) (by simp) x.inner).mp x.facing
  rw [←eq]
  exact range ⟨x.point,x.l,x.r,x.edge,x.along,x.column,
    (front_unchanged geo.front x.inner).mpr mem⟩

theorem complete (geo : Exchange.Geometry S T H G')
    (range : ∀ v : EdgeEquality S T H, v.point.1 ∈ Icc α β)
    (op : Opposite (K:=H) tab bands) (tile : SiteBand.Tiling (discretize S G') α β bands)
    {ab : ColumnBand} (hit : ab ∈ bandsST) : ab ∈ op.blocks.map Seeding.columns := by
  obtain ⟨a,b,pair,width,strict,rfl⟩ := (realBands_spec geo.gp geo.dis _).mp hit
  obtain ⟨l,r,eq⟩ := neighbors_split pair
  have left := gate_range geo range a (by rw [eq];simp)
  have right := gate_range geo range b (by rw [eq];simp)
  obtain ⟨t,mt,nt⟩ := exists_between width
  obtain ⟨band,m,ok,_,_,inside⟩ :=
    tile.locate (left.1.trans_lt (width.trans_le right.2)) ⟨left.1.trans mt.le,nt.le.trans right.2⟩
  rcases block_or_normal op m with ⟨p,q,rfl⟩|⟨w,mw,one,two⟩
  · have le := ok.2 _ inside
    have inc : upperClosure (discretize S G') ⊆ upperClosure S := by
      rw [discretize_exact]
      exact fun _ m => m.1
    have inner : (t,roof (UpperChain T) t) ∈ upperClosure (discretize S G') := by
      obtain ⟨⟨u,mu,lu⟩,_⟩ := (gate_valid geo.gp geo.dis (g:=a) (by rw [eq];simp)).2.1
      obtain ⟨_,v,mv,lv⟩ := (gate_valid geo.gp geo.dis (g:=b) (by rw [eq];simp)).2.1
      exact closure_iff_roof.mpr ⟨(discretize_span _).mpr
        ⟨⟨u,mu,lu.trans mt.le⟩,v,mv,nt.le.trans lv⟩,le⟩
    exact ((strict t ⟨mt,nt⟩).not_ge (closure_iff_roof.mp (inc inner)).2).elim
  rw [one,two] at inside
  exact List.mem_map.mpr ⟨w,mw,unique_overlap (realBands_order geo.gp geo.dis)
    hit (real geo op tile mw) ⟨mt,nt⟩ inside⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
