module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPieces
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphResident
import Mathlib.Tactic

/-! The stored hit lists, including repeated hits by a cell, do not change when only hidden vertices are replaced. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

theorem no_clip (hx : (x.ids root).Nodup) (m : v ∈ x.lane d) (pos : c ∈ x.cuts d) :
    v ≠ c.left := by
  intro e
  subst v
  have off := zone_off hx (List.mem_append_left _
    (cut_in pos rfl (show c.left.cache ∈ c.ids by simp [Cut.ids])))
  exact off.2 (cache_key (inAll m))

theorem segment_transfer {e : BoundRec}
    (hx : (x.ids root).Nodup) (eq : y.cuts = x.cuts) (logic : Logical y J G u')
    {z : SiteData} (mz : z ∈ y.archive (!d)) (ends : e ∈ [z.lo,z.hi])
    (hit : e.hits (x.segment d v)) : e.hits (y.segment d v) := by
  obtain ⟨est,line,ml,l,m,r,n,eqv,edge⟩ := hit
  refine ⟨est,line,ml,l,m,r,n,eqv,?_⟩
  have raw := logic.oriented _ _ mz _ ends est _ ml _ m _ n
  rw [Bool.not_not] at raw
  rcases raw with row|⟨c,mc,left,_⟩
  · exact row.2
  exact (no_clip hx (v:=l) (d:=d) (Consecutive.mem edge).1 (by rw [←eq];exact mc) left.symm).elim

theorem hits_congr {edge edge' : Loc → Loc → Prop}
    (same : ∀ z ∈ x.archive d, ∀ e ∈ [z.lo,z.hi], e.hits edge ↔ e.hits edge') :
    hitList ((candidate x y ll rr stream).archive d) edge' = hitList (x.archive d) edge := by
  change hitList ((x.archive d).map (revise ll rr)) _ = _
  rw [hitList,hitList,List.flatMap_map]
  have cong {f g : SiteData → List ℕ} (ss : List SiteData)
      (eq : ∀ z ∈ ss, f z = g z) : ss.flatMap f = ss.flatMap g := by
    induction ss with
    | nil => rfl
    | cons z ss ih =>
      rw [List.flatMap_cons,List.flatMap_cons,eq _ List.mem_cons_self,
        ih (fun _ m => eq _ (.tail _ m))]
  apply cong
  intro z m
  have left := same z m z.lo List.mem_cons_self
  have right := same z m z.hi (by simp)
  simp only [revise,List.filterMap_cons,List.filterMap_nil,left,right]

theorem unused_hits (off : v ∉ x.lane d) :
    hitList (x.archive (!d)) (x.segment d v) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i m
  obtain ⟨z,_,_,hit⟩ := mem_hitList.mp m
  rcases hit with hit|hit <;>
    obtain ⟨_,_,_,l,_,r,_,e,pair⟩ := hit <;>
    exact off (e ▸ (Consecutive.mem pair).1)

include w
theorem Repaired.new_off (m : v ∈ vs) : v ∉ x.all := by
  obtain ⟨_,survey,_⟩ := w.prior
  obtain ⟨_,_,_,_,phase,_⟩ := survey.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_⟩ := phase.prior
  exact fun hit => link.apart hit m

include stk
theorem Repaired.hit_index (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (tbl : Table y tab seat os current) :
    HitIndex (Codec.candidate x y ll rr stream) seat := by
  obtain ⟨_,_,live,_⟩ := stk.valid
  have same : (Codec.candidate x y ll rr stream).cuts = x.cuts := w.cuts
  constructor
  · intro d v m
    have eq : hitList ((Codec.candidate x y ll rr stream).archive (!d))
          ((Codec.candidate x y ll rr stream).segment d v) = hitList (x.archive (!d)) (x.segment d v) :=
      hits_congr (fun _ site _ ends =>
        ⟨segment_transfer live.graph.unique same logic (revised_site site) ends,
          segment_transfer stk.unique same.symm w.prepared.inside.layout.logical site ends⟩)
    rw [eq,tbl.hits]
    rcases w.parts m with ⟨old,_⟩|⟨_,fresh⟩
    · rw [stk.old _ (inAll old)]
      exact live.hits.segment d v old
    rw [stk.new _ fresh,unused_hits (fun old => w.new_off fresh (inAll old))]
    exact List.Perm.refl _
  intro d c mc
  have eq : hitList ((Codec.candidate x y ll rr stream).archive (!d)) c.edge =
      hitList (x.archive (!d)) c.edge := hits_congr (fun _ _ _ _ => Iff.rfl)
  rw [eq]
  rw [same] at mc
  exact live.hits.shortcut _ _ mc

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
