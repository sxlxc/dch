module
public import DCH.Unified.Merger.DisjointCoreWindow.AfterDisconnect
public import DCH.Merger.SpliceDamage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

def OrientedHits (x : Data) : Prop :=
  ∀ d, ∀ s ∈ x.archive d, ∀ b ∈ [s.lo, s.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ a ∈ l.hitA, ∀ c ∈ l.hitB,
      x.segment (!d) a a c ∨ ∃ k ∈ x.cuts (!d), k.left = a ∧ k.right = c

variable {x : Data} {r : ℕ} {h g : Heap} {tab : IncidentTable}
  {d : Bool} {z : SiteData} {b : BoundRec} {l : Line} {v w : Loc}

theorem orientedHits {I H u} (l : Logical x I H u) : OrientedHits x := l.oriented

theorem OrientedHits.rewire (orient : OrientedHits x) (j : Bool → PointerBridgeSearch.Links) :
    OrientedHits {x with jump := j} := orient

/-- Every two-ended established descriptor occurs in the reverse index of its
oriented edge, including descriptors on a shortcut with no local owner. -/
theorem indexed_end (orient : OrientedHits x) (live : LiveGraph x r h g tab)
    (m : z ∈ x.archive d) (e : b ∈ [z.lo,z.hi]) (k : b.kind = .established)
    (line : l ∈ b.line) (a : v ∈ l.hitA) (c : w ∈ l.hitB) :
    (x.segment (!d) v v w ∧ z.addr ∈ (tab v).hitSites.read) ∨
    ∃ cut ∈ x.cuts (!d), cut.edge v w ∧ z.addr ∈ cut.hitSites.read := by
  have hit (edge : Loc → Loc → Prop) (p : edge v w) :
      z.addr ∈ hitList (x.archive (!(!d))) edge := by
    rw [Bool.not_not]
    have hb : b.hits edge := ⟨k,l,line,v,a,w,c,p⟩
    refine mem_hitList.mpr ⟨z,m,rfl,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    exact e.elim (fun eq => .inl (eq ▸ hb)) (fun eq => .inr (eq ▸ hb))
  rcases orient d z m b e k l line v a w c with p|⟨cut,mc,left,right⟩
  · obtain ⟨pre,post,eq⟩ := p.2
    have mv : v ∈ x.lane (!d) := by simp [eq]
    exact .inl ⟨p,(live.hits.segment _ _ mv).mem_iff.mpr (hit _ p)⟩
  have edge : cut.edge v w := ⟨left.symm,right.symm⟩
  exact .inr ⟨cut,mc,edge,(live.hits.shortcut _ _ mc).mem_iff.mpr (hit _ edge)⟩

theorem hit_capacity {hs : HitSites} {ids : List ℕ} (p : hs.read.Perm ids) :
    ids.toFinset.card ≤ 4 := by
  apply (List.toFinset_card_le _).trans
  rw [← p.length_eq]
  exact (List.length_filterMap_le ..).trans (by simp)

theorem cut_addr_inj (graph : Graph x r h) {a b : Cut} (ma : a ∈ x.cuts d)
    (mb : b ∈ x.cuts d) (eq : a.addr = b.addr) : a = b := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2.1
  have sub : x.cuts d ⊆ x.cuts false ++ x.cuts true := by
    cases d
    · exact List.subset_append_left ..
    exact List.subset_append_right ..
  exact List.inj_on_of_nodup_map ((Cut.addr_sub _).nodup nd) (sub ma) (sub mb) eq

theorem linked_iff (graph : Graph x r h) {cut : Cut} (mc : cut ∈ x.cuts v.side) :
    cut ∈ linkedCut x v ↔ v.shortcut = some cut.addr := by
  constructor
  · intro e
    change linkedCut x v = some cut at e
    unfold linkedCut at e
    have yes := List.find?_some e
    exact (beq_iff_eq.mp yes).symm
  intro e
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨cut,mc,beq_iff_eq.mpr e.symm⟩ :
      (linkedCut x v).isSome)
  have yes := List.find?_some hq
  have key : some q.addr = v.shortcut := beq_iff_eq.mp yes
  have eq := cut_addr_inj graph (List.mem_of_find?_eq_some hq) mc (Option.some.inj (key.trans e))
  subst q;exact hq

end DCH.Unified.Merger.DisjointCoreWindow
