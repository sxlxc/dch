module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Sweep
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Reports
import Mathlib.Tactic

/-! Assign each live row on the marked tape to its signal. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}

variable {d : Bool} {last : Heap} {zs : List SiteData} {later : List Event}
open CertRefine

def Signal.ids : Signal → List ℕ
  | .prior z => z.ids
  | .turn (.pause z _) => z.ids
  | .turn (.select i) => [i]
  | .turn (.invert job) => (Op.invert job).aux

def Signal.live (x : Data) (d : Bool) (frame : Heap) : Signal → Prop
  | .prior _ => True
  | .turn (.pause z _) => Clean frame z
  | .turn o => Op.live x (!d) frame o

theorem Signal.live_mono {a : Signal} (r : a.live x d frame) (inc : Seed.Contains frame last) :
    a.live x d last := by
  cases a with
  | prior => trivial
  | turn o =>
    cases o with
    | pause => exact Clean.mono r inc
    | select => trivial
    | invert j =>
      have extend {east : Bool} {z : BoundRec} (a : Anchor x (!d) frame east z) :
          Anchor x (!d) last east z := by
        refine ⟨a.1,inc _ _ a.2.1,?_⟩
        exact fun _ m => ⟨inc _ _ (a.2.2 _ m).1,(a.2.2 _ m).2⟩
      exact ⟨extend r.1,extend r.2⟩

structure Arrangement (x : Data) (d : Bool) (base frame : Heap) (fresh : List Event)
    (p q : Word) (ds : List Signal) (ys : List SiteData) : Prop where
  seg : Segment frame p q ds (ds.flatMap Signal.ids)
  rows : Region frame base (fresh.map Event.slot ++ ds.flatMap Signal.ids ++ dividers fresh)
  live : ∀ a ∈ ds, Signal.live x d frame a
  parked : ds.filterMap Signal.parked = ys

theorem Arrangement.distinct (a : Arrangement x d base frame fresh p q ds done) :
    (ds.flatMap Signal.ids).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp a.rows.unique).1).2.1

theorem Arrangement.append {w : Word}
    (a : Arrangement x d base frame fresh p q ds done)
    (b : Arrangement x d frame last later q w es zs) :
    Arrangement x d base last (later ++ fresh) p w (es ++ ds) (zs ++ done) := by
  have rows : Region last base
      ((later ++ fresh).map Event.slot ++ (es ++ ds).flatMap Signal.ids ++ dividers (later ++ fresh)) := by
    apply (b.rows.compose a.rows).perm
    apply List.perm_iff_count.mpr
    intro i
    simp only [List.count_append,dividers,List.flatMap_append,List.map_append]
    omega
  refine ⟨?_,rows,?_,by rw [List.filterMap_append,a.parked,b.parked]⟩
  · rw [List.flatMap_append]
    apply a.seg.append b.seg b.rows.keep
    rw [←List.flatMap_append]
    exact (List.nodup_append.mp (List.nodup_append.mp rows.unique).1).2.1
  intro s m
  exact (List.mem_append.mp m).elim (b.live _) (fun n => Signal.live_mono (a.live _ n) b.rows.keep)

theorem Arrangement.saved_site (reg : Region frame base z.ids)
    (seg : Segment frame p q [.prior z] z.ids) :
    Arrangement x d base frame [] p q [.prior z] [] := by
  refine ⟨by simpa [Signal.ids] using seg,by simpa [Signal.ids,dividers] using reg,?_,rfl⟩
  intro a m
  obtain rfl := List.mem_singleton.mp m
  trivial

theorem signal_ids (os : List Op) :
    ((os.map Signal.turn).flatMap Signal.ids).Perm
      (os.flatMap Op.aux ++ os.filterMap Op.spare ++ (os.filterMap Op.parked).flatMap SiteData.ids) := by
  induction os with
  | nil => exact .refl _
  | cons o os ih =>
    apply List.perm_iff_count.mpr
    intro i
    have h := ih.count_eq i
    cases o <;> simp only [List.map_cons,List.flatMap_cons,List.filterMap_cons,Op.spare,Op.parked,
      Signal.ids,Op.aux,List.count_append,List.count_nil,List.count_cons] at h ⊢ <;> omega

theorem Arrangement.scan {batch : List ℕ}
    (keys : Region frame base (added fresh (batch ++ os.filterMap Op.spare) done))
    (park : os.filterMap Op.parked = done)
    (header : Segment frame p q (os.map Signal.turn)
      (batch ++ os.filterMap Op.spare ++ done.flatMap SiteData.ids))
    (twins : TwinRows x (!d) frame os batch)
    (retained : ∀ z ∈ done, Clean frame z) :
    Arrangement x d base frame fresh p q (os.map Signal.turn) done := by
  have perm := signal_ids os
  rw [twins.1,park] at perm
  refine ⟨⟨header.tape,header.top,header.distinct,fun _ m => perm.mem_iff.mpr (header.inside m)⟩,
    keys.perm ((perm.symm.append_left _).append_right _),?_,?_⟩
  · intro a m
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
    cases o with
    | select => trivial
    | invert => exact twins.2 _ mo
    | pause z p =>
      apply retained
      rw [←park]
      exact List.mem_filterMap.mpr ⟨_,mo,rfl⟩
  rw [List.filterMap_map]
  exact park

end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
