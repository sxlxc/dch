module
public import DCH.Unified.Merger.SpineFront.Pins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

def packetAlive (x : Data) (b : Bool) (a : Anchors) (flip : Bool) (xs : List Point) :=
  detected (choiceOf x a.pivot) (packet flip b xs)

def obsolete (x : Data) (b : Bool) (a : Anchors) (lo hi : Loc) (flip : Bool) (xs : List Point) :=
  removal x b a lo hi (packetAlive x b a flip xs)

theorem obsolete_empty_of_clear {x : Data} {b flip : Bool} {a : Anchors}
    {lo hi : Loc} {xs : List Point} (clear : a.pivot.shortcut = none) :
    obsolete x b a lo hi flip xs = ∅ := by
  ext c
  simp [obsolete,removal,clear]

theorem obsolete_owner {c : Cut} (mc : c ∈ obsolete x b a lo hi flip xs) :
    a.pivot.shortcut = some c.addr :=
  (Finset.mem_filter.mp mc).2.1

include post

theorem PostSlab.point (edit : PerturbedEdit I K b p xs J G flip) :
    a.pivot.point = real K b p := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨left,right,eq⟩ := post.near.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  obtain ⟨v,m,pt,addr⟩ := post.logical.names p edit.pivot.1
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have same := List.inj_on_of_nodup_map nd.2.1.1.1.1 mp (inAll m) (post.pivot.trans addr.symm)
  rw [same,pt,edit.pivot.2.1]

theorem PostSlab.tests (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∃ view,
      TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view ∧
      view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) := by
  filter_upwards [post.logical.cert,edit.geometry] with τ cert call
  obtain ⟨step,gone,_⟩ := call
  have point : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
    rw [Loc.eval,post.point edit,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  rw [←point] at step gone
  exact makeView (cert.directions b) post.near.span step gone

theorem PostSlab.center_candidate : Candidate x b a (choiceOf x a.pivot) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  unfold choiceOf
  cases e : a.pivot.shortcut with
  | none =>
    have eq : linkedCut x a.pivot = none := List.find?_eq_none.mpr (by simp [e])
    rw [eq];exact .empty e
  | some i =>
    have mem := live.graph.shortcut _ (inAll mp) i e
    rw [lane_side live.graph mp] at mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    have eq := (linked_iff live.graph (show c ∈ x.cuts a.pivot.side by
      rw [lane_side live.graph mp];exact mc)).mpr e
    rw [eq];exact .linked c mc e

theorem PostSlab.decision (edit : PerturbedEdit I K b p xs J G flip) :
    AllOwners x b a lo hi (packet flip b xs) ∧
    ∀ᶠ τ in levels, obsolete x b a lo hi flip xs =
      expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  constructor
  · unfold AllOwners
    filter_upwards [post.tests edit,edit.geometry,packet_signs live.graph post.logical b flip xs]
      with τ spec step signs
    obtain ⟨view,tst,fresh⟩ := spec
    intro q mq c mc
    apply tst.winner live.graph (ticket_shrink step.1 b) _ (signs _ mq) mc
    exact List.mem_append_left _ (List.mem_append_right _ (fresh.symm ▸ List.mem_map_of_mem mq))
  filter_upwards [post.tests edit,
    candidate_sign (lo:=lo) (hi:=hi) live.graph post.logical post.center_candidate flip xs] with τ spec sign
  obtain ⟨view,tst,fresh⟩ := spec
  exact tst.removal_eq live.graph (sign _ _ _ tst fresh)

theorem PostSlab.packet_flag (edit : PerturbedEdit I K b p xs J G flip)
    {ps : MarkList} (pts : ps.map Prod.snd = packet flip b xs) :
    flag x a lo hi ps = packetAlive x b a flip xs := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨τ,⟨view,tst,fresh⟩,own,sgn⟩ := (post.tests edit |>.and
    ((post.decision edit).1.and
      (candidate_sign (lo:=lo) (hi:=hi) live.graph post.logical post.center_candidate flip xs))).exists
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  apply Bool.eq_iff_iff.mpr
  rw [flag_iff,choice_word live.graph (inAll mp),pts,packetAlive,sgn _ _ _ tst fresh]
  constructor
  · rintro ⟨i,eq,q,mq,hit⟩
    have owner : a.pivot.shortcut = some i := by
      cases e : a.pivot.shortcut <;> simp [e,optPtr] at eq ⊢
      exact eq
    have mem := live.graph.shortcut _ (inAll mp) _ owner
    rw [lane_side live.graph mp] at mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,ev,high⟩ := (own q mq c mc).mp hit
    exact ⟨c,mc,owner,k,ev,_,fresh.symm ▸ List.mem_map_of_mem mq,high⟩
  rintro ⟨c,mc,link,k,ev,q,mq,hit⟩
  rw [fresh] at mq
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mq
  exact ⟨_,by rw [link];rfl,u,mu,(own _ mu c mc).mpr ⟨k,ev,hit⟩⟩

/-- A live defining endpoint gives an inward shortcut witness under the
fixed-tip premise used by the obstruction example. -/
theorem PostSlab.surviving_tip (edit : PerturbedEdit I K b p xs J G flip)
    (chords : Chords x b) {c : Cut} (mc : c ∈ x.cuts b)
    (tip : c.left.point = a.pivot.point ∨ c.right.point = a.pivot.point) :
    ∀ᶠ τ in levels, ∃ k ∈ x.family τ b, c.symbolic.evalOption τ = some k ∧
      k.effective ((painted τ J G).side b).toFinset ∧
      (k.left ∉ ((painted τ J G).side b).toFinset ∨
        k.right ∉ ((painted τ J G).side b).toFinset) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  filter_upwards [post.tests edit,edit.geometry] with τ spec call
  obtain ⟨_,tst,_⟩ := spec
  obtain ⟨k,ev,mk⟩ := cut_eval tst.direction mc
  exact ⟨_,mk,ev,tst.endpoint_effective live.graph call.1.legal chords mc ev tip⟩

end DCH.Unified.Merger.SpineFront
