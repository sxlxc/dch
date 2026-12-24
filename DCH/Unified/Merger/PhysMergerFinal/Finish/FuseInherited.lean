module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWas
public import DCH.Merger.MarkerScheduleZone
public import DCH.Unified.Merger.DisjointCore.ArchiveSpacing
public import DCH.Unified.Merger.PhysMergerFinal.Border.Untouched
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


open MarkerGap Exchange
variable {x dst : Data} {d : Bool} {js : List Fuse.Job} {j : Fuse.Job} {M : Finset Shortcut}


variable {y src old : Data} {J : Inputs} {I : Params → Inputs}

open SpineCore SpineCore.Init
variable {ps qs : List SiteData} {g h : Heap} {vs : List Loc} {a : Loc}

variable {b : Bool} {zz : SiteData} {w : ℝ}

variable {p q r : SiteEnd S T H} {tab : CandidateTable S} {s : Sites tab p q}
  {V : Finset Point} {ms : List SiteData}
  {hs : List (MarkerGap S T H)}

variable {view : SpliceView} {left right : Point} {w : SiteData}
  {prev : List (MarkerGap V T H)}

variable {prior aft : List SiteData} {M₀ : Finset Shortcut}

theorem passes_old (a : History.Pair τ V T H R prior aft)
    (spacing : ArchiveSpacing τ V T H prior)
    (old : MarkerGap V T H) (mo : old ∈ a.archive.markerGaps) :
    Chord.passes old H := by
  have rate := spacing.on_sites a.strip a.range a.archive (by
    rw [←names_inside]
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins (a.ordinary.imp fun _ _ m => m.low))
  rw [←a.archive.marker_fields] at rate
  intro u hu v hv y hy z hz e he uv vy yz ze bound
  have local_ (r) (pos : r ∈ Icc u.1 e.1) : r ∈ old.slab :=
    ⟨bound.1.trans_le pos.1,pos.2.trans_lt bound.2⟩
  obtain ⟨l,r⟩ := a.archive.schedule.ends _ mo
  have left : a.e.point.1 ≤ old.lo.1 := (a.archive.schedule.bounded _ l).1
  have right : old.hi.1 ≤ a.f.point.1 := (a.archive.schedule.bounded _ r).2
  obtain ⟨w,mw,mem⟩ := rate _ hu _ hv _ hy _ hz _ he uv vy yz ze (fun _ pos =>
    a.archive.gap_zone mo (local_ _ pos)
      ⟨left.trans_lt (local_ _ pos).1,(local_ _ pos).2.trans_le right⟩)
    ⟨_,l,bound.1.le⟩ ⟨_,r,bound.2.le⟩
  exact a.archive.schedule.clear _ mo _ mw (local_ _ mem)

local notation "same" => clippedRegion (upperClosure T) M₀ = clippedRegion (upperClosure T) H

theorem outside_archives (a : History.Pair τ V T H R prior aft)
    (spacing : ArchiveSpacing τ V T H prior)
    (new_ : History.Pair τ S T H K ss us)
    (loss : ∀ m ∈ new_.archive.markerGaps,
      Was a.archive.markerGaps m.lo m.hi ∨ ∃ n ∈ gs, n.lo = m.lo ∧ n.hi = m.hi)
    (eq : same) :
    SpliceView.SpacedOn T M₀ new_.archive.markerSet
      (forwardZone S T M₀ ∩ outside (gs.map (MarkerSchedule.recast eq))) := by
  intro u hu v hv y hy z hz e he uv vy yz ze area left right
  by_contra miss
  have zone := area ⟨(uv.trans vy).le,(yz.trans ze).le⟩
  have inc : y.1 ∈ forwardZone S T H := by
    have chains : UpperChain (discretize T H) = UpperChain (discretize T M₀) :=
      chain_eq_closure (by rw [discretize_exact,discretize_exact,eq])
    unfold forwardZone
    rw [chains]
    exact zone.1
  obtain ⟨m,mem,l,r⟩ := new_.archive.schedule.middle (uv.trans vy) (yz.trans ze) inc left right miss
  rcases loss m mem with kept|⟨n,mn,l',r'⟩
  · obtain ⟨o,mo,lo,hi⟩ := kept (new_.archive.schedule.width _ mem)
    have vert {f} (x : f ∈ ClippedChain T M₀) : f ∈ ClippedChain T H := by
      unfold ClippedChain
      rw [←eq]
      exact x
    exact passes_old a spacing o mo _ (vert hu) _ (vert hv) _ (vert hy) _ (vert hz) _ (vert he)
      uv vy yz ze (by rw [←lo,←hi];exact ⟨l,r⟩)
  apply zone.2 _ (List.mem_map_of_mem (f:=MarkerSchedule.recast eq) mn)
  change y.1 ∈ n.slab
  rw [MarkerGap.slab,l',r']
  exact ⟨l.trans (uv.trans vy),(yz.trans ze).trans r⟩

theorem reverse_plan (a : History.Pair τ V T H R prior aft)
    (spacing : ArchiveSpacing τ V T H prior)
    (new_ : History.Pair τ S T H K (ps ++ ms ++ qs) us)
    (fit : History.plain x (!d) = ps ++ ms ++ qs)
    (rows : ∀ z ∈ ps ++ qs, Inherited τ S a.archive.markerGaps z)
    (cross : ArchiveNames.Crossings x)
    (eq : same) (apart : Apart T M₀) :
    Schedule τ x d S T H M₀ (jobs ms) := by
  obtain ⟨ls,le,durable,loss⟩ := subset_plan new_ rows
  have active := new_.strip.front
  have ordinary := Eq.mpr (congrArg (List.Forall₂ (History.Corresponds τ)
    (Exchange.inside new_.archive)) fit) new_.ordinary
  have hold : Braced (.equality new_.e) (.equality new_.f) K :=
    ⟨_,_,_,_,rfl,rfl,new_.strip,new_.range,new_.reverseRange⟩
  let targets := ls.map (MarkerSchedule.recast eq)
  have endpoints : ∀ m ∈ targets, m.lo ∈ new_.archive.markerSet ∧ m.hi ∈ new_.archive.markerSet ∧
      ∀ z ∈ new_.archive.markerSet, z.1 ∉ m.slab := by
    intro m mem
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mem
    have m' := le.subset mu
    have ends := new_.archive.schedule.ends _ m'
    exact ⟨ends.1,ends.2,new_.archive.schedule.clear _ m'⟩
  refine ⟨new_.archive.markerSet,targets,durable.recast eq active,List.pairwise_map.mpr
    (new_.archive.schedule.sorted.sublist le),fun m e => (endpoints m e).2.2,
    exits_from _ ordinary cross,?_,?_⟩
  · intro N ok
    apply protected_origins (s:=new_.archive) _
      (show Historical.Preserves S T H N new_.archive.markerSet from
        ⟨active,ok.active,ok.apart,fun p mp w => ok.contacts _ mp (eq.symm ▸ w)⟩)
    rw [←names_inside]
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins (ordinary.imp fun _ _ row => row.low)
  intro N done
  have density := done.spacing apart (fun m e => And.intro (endpoints m e).1 (endpoints m e).2.1)
    (outside_archives a spacing new_ loss eq)
  refine (regular_archive new_.archive hold ordinary ?_ density).2
  exact ⟨active,done.active,done.apart,fun p mp w =>
    ((done.exterior _ (fun m e => (endpoints m e).2.2 _ mp)).contacts p rfl).mp (eq.symm ▸ w)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
