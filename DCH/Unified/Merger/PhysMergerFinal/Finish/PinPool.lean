module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinTransfer
public import DCH.Unified.Merger.SpineCore.PivotAnchor
import Mathlib.Tactic

/-! A common shortcut bounds the number of site boundaries separating two covered locators. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open DisjointCoreCreate
open Excursion (tags)
variable {x y : Data} {base : Heap} {v w : Loc} {ls rs : Tip.Register} {i : ℕ}
  {F : Loc → Loc} {l r l' r' : List Loc} {A : Inputs} {c : Columns}


open Seek
open Cross (Stu)
variable {mid pre post : List SiteData}

theorem common_pool (m : Cross.Model τ A I x c) (graph : Graph x i base)
    (P : Seek.PairAt τ A x d) (mw : w ∈ x.lane d) (mv : v ∈ x.lane d)
    (same : w.shortcut = v.shortcut) (mark : v.shortcut ≠ none)
    (le : (w.eval τ).1 ≤ (v.eval τ).1)
    (pos : (v.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1) :
    (∃ y ∈ spine x, y.polarity = !d ∧ (w.eval τ).1 ∈ Ioo (c.lo y) (c.hi y)) ∧
      ∃ pool : Finset ℝ, pool.card ≤ 5 ∧ ∀ z ∈ spine x,
        c.hi z ∈ Ioc (w.eval τ).1 (v.eval τ).1 → c.hi z ∈ pool := by
  obtain ⟨j,tag⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr mark)
  have cuts := graph.shortcut v (inAll mv) j tag
  rw [DisjointCoreFront.lane_side graph mv] at cuts
  obtain ⟨cut,mc,rfl⟩ := List.mem_map.mp cuts
  have dir := m.cert.directions d
  obtain ⟨a,y,ma,my,ca,cy,_,_,ins,run⟩ := dir.brackets cut mc
  obtain ⟨u,pair,_,hit⟩ := Ends.enter_of (x:=x) (d:=d) (Selective.increasing m d) ma ca run ins
  obtain ⟨k,ev,above⟩ := (dir.owners _ mv _ mc).mp tag
  have mk : k ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,ev⟩)
  obtain ⟨j,ej,nextAbove⟩ := (dir.owners _ pair.mem.2 _ mc).mp hit
  obtain rfl := Option.some.inj (ev.symm.trans ej)
  have inside := (run _ mv).mp tag
  have adj := pair.eval (dir.source.trans (m.pad.legal.side_canonical d))
  have below {v : Loc} (mv : v ∈ x.lane d) (ne : v.shortcut ≠ some cut.addr) :
      (v.eval τ).2 ≤ k.height (v.eval τ).1 :=
    le_of_not_gt fun lt => ne ((dir.owners _ mv _ mc).mpr ⟨k,ev,lt⟩)
  have tip := vertex_of_lane dir m.pad.legal mv
  have hid : Hidden (Stu A d) (x.family τ d) k (a.eval τ) (u.eval τ) (v.eval τ) (y.eval τ) :=
    ⟨mk,dir.apart,adj,tip,vertex_of_lane dir m.pad.legal my,
      below ma ca,below my cy,nextAbove,above,adj.2.2.2 _ tip inside.1,inside.2⟩
  obtain ⟨F⟩ := hid.faces
  have lt := F.high.trans_le
    (adj.2.2.2 _ (vertex_of_lane dir m.pad.legal mw) ((run _ mw).mp (same.trans tag)).1)
  have early : P.e.point.1 ≤ (w.eval τ).1 := by
    by_contra! later
    exact (hid.lower F P ⟨lt.trans later,pos.1⟩ (P.range P.e)).ne
      (Seeding.common P.strip P.e (P.range P.e))
  have range : (w.eval τ).1 ∈ Icc P.e.point.1 P.f.point.1 := ⟨early,le.trans pos.2⟩
  have fw := forward_of_le P range (hid.lower F P ⟨lt,le⟩ range).le
  refine ⟨?_,hid.pool F m P lt.le (fun t mt =>
    hid.lower F P ⟨lt.trans mt.1,mt.2⟩ ⟨early.trans mt.1.le,mt.2.trans pos.2⟩)⟩
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) :
      (w.eval τ).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex (Selective.vertex m mw)
  obtain ⟨_,ld,z,mz,eq,hi⟩ := Axis.landing P.archive P.ordinary (m.shape.bounds d)
    ⟨early,range.2.lt_of_ne (ne P.f)⟩ fw ne
  rw [←m.shape.streams] at mz
  obtain ⟨mem,pol⟩ := List.mem_filter.mp mz
  exact ⟨z,mem,beq_iff_eq.mp pol,strict_inside m P mw mem (beq_iff_eq.mp pol) ⟨eq.le.trans ld.le,hi⟩⟩

theorem post_member {a t : ℝ} {pool : Finset ℝ} {q : SiteData}
    (ord : Ordered x c) (eq : spine x = pre ++ (mid ++ post))
    (mq : q ∈ mid) (near : a < c.hi q) (mz : z ∈ post) (pos : c.lo z ≤ t)
    (cap : pool.card ≤ 5) (cover : ∀ y ∈ spine x, c.hi y ∈ Ioc a t → c.hi y ∈ pool) :
    z ∈ post.take 6 := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mz
  have m : ∀ v ∈ l, v ∈ spine x := by intro v h;simp [eq,h]
  have sorted := ord.sorted
  rw [eq] at sorted
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp (List.pairwise_append.mp sorted).2.1
  obtain ⟨lt,_,compare⟩ := List.pairwise_append.mp tail
  have nd : (l.map c.hi).Nodup := by
    apply List.Pairwise.imp (R:=fun u v => u < v) (fun e => ne_of_lt e)
    rw [List.pairwise_map]
    exact lt.imp_of_mem fun _ mv e => e.trans_lt (ord.width _ (m _ mv))
  have lim : (l.map c.hi).toFinset ⊆ pool := by
    intro i mi
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mi)
    exact cover _ (m _ mv) ⟨(near.trans_le (cross q mq _ (List.mem_append_left _ mv))).trans
      (ord.width _ (m _ mv)),(compare _ mv _ List.mem_cons_self).trans pos⟩
  have few := (Finset.card_le_card lim).trans cap
  rw [List.toFinset_card_of_nodup nd,List.length_map] at few
  rw [List.take_append]
  have e : 6-l.length = (5-l.length)+1 := by omega
  rw [e,List.take_succ_cons]
  exact List.mem_append_right _ List.mem_cons_self

theorem extra_post (st : Stable job F l r)
    (m : Cross.Model τ A I job.x c) (P : Seek.PairAt τ A job.x b)
    (split : spine job.x = pre ++ (job.rows.map Prod.snd ++ post))
    (marg : Exterior job τ c pre post)
    (mv : v ∈ job.x.lane b) (mz : z ∈ pre ++ post) (pol : z.polarity = !b)
    (pos : Selective.Located τ c v z) (extra : Extra job.hi v r) :
    z ∈ post.take 6 := by
  obtain ⟨_,_,_,live,_⟩ := (before job).physical
  have hi : job.hi ∈ job.x.lane b := by simp [st.past]
  have cur : z ∈ spine job.x := by simp [split];simp at mz;tauto
  have ord := Selective.increasing m b
  rw [st.past] at ord
  obtain ⟨_,tail,_⟩ := List.pairwise_append.mp ord
  obtain ⟨_,tl⟩ := List.pairwise_cons.mp tail
  have lt := (List.pairwise_cons.mp (List.pairwise_cons.mp tl).2).1 v
    ((List.take_sublist 1 r).subset extra.1)
  have low := (List.pairwise_cons.mp tail).1 job.hi (.tail _ List.mem_cons_self)
  have inPost := (marg _ mz pol _ (strict_inside m P mv cur pol pos)).resolve_left
    (fun h => (low.trans lt).not_gt h.2)
  obtain ⟨⟨y,my,off,site⟩,pool,cap,cover⟩ := common_pool m live.graph P hi mv extra.2.1
    extra.2.2 lt.le (in_zone m P cur pol pos).1
  have mid : y ∈ job.rows.map Prod.snd := by
    by_contra bad
    have ext : y ∈ pre ++ post := by simp [split,bad] at my;simp;tauto
    rcases marg y ext off _ site with e|e
    · exact low.not_gt e.2
    exact lt_irrefl _ e.2
  exact post_member m.shape.order split mid site.2 inPost.1 pos.1 cap cover

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
