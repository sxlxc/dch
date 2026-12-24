module

public import DCH.Unified.Bootstrap.PolyNavAlloc
import Mathlib.Tactic

/-! Pure algebraic zipper (`AscentPath`), page-linking/validity invariants,
and mid-ascent physical invariants (`AscentStack`, `AscentNodesOk`, `EventQueue`,
`MidNavRep`) for polymorphic 12-field B-tree insertion (`PolyNavPut`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavZipper
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open DCH.IntervalTree.BTree (Growth)
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open scoped Classical

/-! ### 1. Pure Page & Tree Combinatorics -/

section PureComb

/-- Every `.fork` in a `RecordKeys.Page` is linked cleanly from its children's extrema. -/
def pageLinked {α : Type*} : RecordKeys.Page α → Prop
  | .tip _ => True
  | .fork lo hi a b l r =>
      lo = l.low ∧ hi = r.high ∧ a = l.high ∧ b = r.low ∧ pageLinked l ∧ pageLinked r

/-- Every internal routing page in a `RecordKeys.Tree h` satisfies `pageLinked`. -/
def treePageLinked : (h : ℕ) → RecordKeys.Tree h → Prop
  | 0, _ => True
  | h + 1, t => pageLinked t.2.dir ∧ ∀ ch ∈ pageItems t.2.dir, treePageLinked h ch.data

/-- Every internal routing page in a `RecordKeys.Root` satisfies `pageLinked`. -/
def rootPageLinked : RecordKeys.Root → Prop
  | .empty => True
  | .live h t => treePageLinked h t

theorem rootPageLinked_empty : rootPageLinked .empty := trivial

theorem pageLinked_link {α : Type*} {l r : RecordKeys.Page α}
    (hl : pageLinked l) (hr : pageLinked r) :
    pageLinked (RecordKeys.Page.link l r) :=
  ⟨rfl, rfl, rfl, rfl, hl, hr⟩

theorem pageLinked_close {α : Type*} (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α)
    (hp : pageLinked p)
    (hfs : ∀ f ∈ fs, match f with | .left r => pageLinked r | .right l => pageLinked l) :
    pageLinked (RecordKeys.Page.close fs p).ret := by
  induction fs generalizing p with
  | nil => exact hp
  | cons f rest ih =>
    apply ih
    · cases f with
      | left r => exact pageLinked_link hp (hfs (.left r) List.mem_cons_self)
      | right l => exact pageLinked_link (hfs (.right l) List.mem_cons_self) hp
    · exact fun g hg => hfs g (List.mem_cons_of_mem _ hg)

theorem pageLinked_pairs {α : Type*} (ps : List (RecordKeys.Page α))
    (hps : ∀ p ∈ ps, pageLinked p) :
    ∀ p ∈ (RecordKeys.Page.pairs ps).ret, pageLinked p := by
  induction ps using RecordKeys.Page.pairs.induct with
  | case1 => intro _ h; simp [RecordKeys.Page.pairs] at h
  | case2 a =>
    intro p hp
    simp only [RecordKeys.Page.pairs, List.mem_singleton] at hp
    exact hp ▸ hps a List.mem_cons_self
  | case3 a b xs ih =>
    intro p hp
    simp only [RecordKeys.Page.pairs, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact pageLinked_link (hps a List.mem_cons_self) (hps b (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ih (fun q hq => hps q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))) p htail

theorem pageLinked_collapse {α : Type*} (fb : RecordKeys.Page α) (ps : List (RecordKeys.Page α))
    (hfb : pageLinked fb) (hps : ∀ p ∈ ps, pageLinked p) :
    pageLinked (RecordKeys.Page.collapse fb ps).ret := by
  induction ps using RecordKeys.Page.collapse.induct fb with
  | case1 => simpa [RecordKeys.Page.collapse] using hfb
  | case2 a => simpa [RecordKeys.Page.collapse] using hps a List.mem_cons_self
  | case3 a b xs pass ih =>
    simp only [RecordKeys.Page.collapse]
    exact ih (pageLinked_pairs (a :: b :: xs) hps)

theorem pageLinked_build {α : Type*} (fb : RecordKeys.Item α) (xs : List (RecordKeys.Item α)) :
    pageLinked (RecordKeys.Page.build fb xs).ret := by
  apply pageLinked_collapse (.tip fb) (xs.map .tip) trivial
  intro p hp
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
  trivial

/-- Seeking in a `pageLinked` page and immediately closing reconstructs the exact same page. -/
theorem page_close_seek {α : Type*} (x : RecordKeys.Key) (p : RecordKeys.Page α)
    (hlnk : pageLinked p) (fs : List (RecordKeys.Page.Frame α)) :
    (RecordKeys.Page.close (RecordKeys.Page.seek x p fs).ret.1.path
      (.tip (RecordKeys.Page.seek x p fs).ret.1.entry)).ret =
    (RecordKeys.Page.close fs p).ret := by
  induction p generalizing fs with
  | tip e => rfl
  | fork lo hi a b l r il ir =>
    obtain ⟨rfl, rfl, rfl, rfl, hl, hr⟩ := hlnk
    simp only [RecordKeys.Page.seek]
    split
    · exact il hl (.left r :: fs)
    · exact ir hr (.right l :: fs)

theorem page_seek_frames_linked {α : Type*} (x : RecordKeys.Key) (p : RecordKeys.Page α)
    (hlnk : pageLinked p) (fs : List (RecordKeys.Page.Frame α))
    (hfs : ∀ f ∈ fs, match f with | .left r => pageLinked r | .right l => pageLinked l) :
    ∀ f ∈ (RecordKeys.Page.seek x p fs).ret.1.path,
      match f with | .left r => pageLinked r | .right l => pageLinked l := by
  induction p generalizing fs with
  | tip _ => exact hfs
  | fork lo hi a b l r il ir =>
    obtain ⟨_, _, _, _, hl, hr⟩ := hlnk
    simp only [RecordKeys.Page.seek]
    split
    · refine il hl (.left r :: fs) ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hr
      · exact hfs f hm
    · refine ir hr (.right l :: fs) ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hl
      · exact hfs f hm

theorem pageItems_pairs {α : Type*} (ps : List (RecordKeys.Page α)) :
    (RecordKeys.Page.pairs ps).ret.flatMap pageItems = ps.flatMap pageItems := by
  induction ps using RecordKeys.Page.pairs.induct with
  | case1 => rfl
  | case2 _ => rfl
  | case3 a b xs ih =>
    simp [RecordKeys.Page.pairs, RecordKeys.Page.link, pageItems, ih, List.append_assoc]

theorem pageItems_collapse {α : Type*} (fb : RecordKeys.Page α) (ps : List (RecordKeys.Page α))
    (hne : ps ≠ []) :
    pageItems (RecordKeys.Page.collapse fb ps).ret = ps.flatMap pageItems := by
  induction ps using RecordKeys.Page.collapse.induct fb with
  | case1 => exact (hne rfl).elim
  | case2 a => simp [RecordKeys.Page.collapse]
  | case3 a b xs pass ih =>
    simp only [RecordKeys.Page.collapse]
    have hnePass : pass.ret ≠ [] := by simp [pass, RecordKeys.Page.pairs]
    rw [ih hnePass]
    exact pageItems_pairs (a :: b :: xs)

theorem pageItems_build {α : Type*} (fb : RecordKeys.Item α) (xs : List (RecordKeys.Item α))
    (hne : xs ≠ []) :
    pageItems (RecordKeys.Page.build fb xs).ret = xs := by
  have hneMap : xs.map RecordKeys.Page.tip ≠ [] := by simp [hne]
  rw [RecordKeys.Page.build, pageItems_collapse _ _ hneMap]
  clear hne hneMap fb
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [pageItems, ih]

theorem pageValidKeys_low {α : Type*} {tag : Point → ℕ} {p : RecordKeys.Page α}
    (vp : pageValidKeys tag p) : ∀ r ∈ p.low.origin, r.Valid tag := by
  cases p with
  | tip _ => exact vp.1
  | fork _ _ _ _ _ _ => exact vp.1

theorem pageValidKeys_high {α : Type*} {tag : Point → ℕ} {p : RecordKeys.Page α}
    (vp : pageValidKeys tag p) : ∀ r ∈ p.high.origin, r.Valid tag := by
  cases p with
  | tip _ => exact vp.2
  | fork _ _ _ _ _ _ => exact vp.2.1

theorem pageValidKeys_link {α : Type*} {tag : Point → ℕ} {l r : RecordKeys.Page α}
    (vl : pageValidKeys tag l) (vr : pageValidKeys tag r) :
    pageValidKeys tag (RecordKeys.Page.link l r) :=
  ⟨pageValidKeys_low vl, pageValidKeys_high vr, pageValidKeys_high vl, pageValidKeys_low vr, vl, vr⟩

theorem pageValidKeys_close {α : Type*} {tag : Point → ℕ}
    (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α)
    (vp : pageValidKeys tag p)
    (vfs : ∀ f ∈ fs, match f with | .left r => pageValidKeys tag r | .right l => pageValidKeys tag l) :
    pageValidKeys tag (RecordKeys.Page.close fs p).ret := by
  induction fs generalizing p with
  | nil => exact vp
  | cons f rest ih =>
    apply ih
    · cases f with
      | left r => exact pageValidKeys_link vp (vfs (.left r) List.mem_cons_self)
      | right l => exact pageValidKeys_link (vfs (.right l) List.mem_cons_self) vp
    · exact fun g hg => vfs g (List.mem_cons_of_mem _ hg)

theorem pageValidKeys_pairs {α : Type*} {tag : Point → ℕ} (ps : List (RecordKeys.Page α))
    (vps : ∀ p ∈ ps, pageValidKeys tag p) :
    ∀ p ∈ (RecordKeys.Page.pairs ps).ret, pageValidKeys tag p := by
  induction ps using RecordKeys.Page.pairs.induct with
  | case1 => intro _ h; simp [RecordKeys.Page.pairs] at h
  | case2 a =>
    intro p hp; simp only [RecordKeys.Page.pairs, List.mem_singleton] at hp
    exact hp ▸ vps a List.mem_cons_self
  | case3 a b xs ih =>
    intro p hp; simp only [RecordKeys.Page.pairs, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact pageValidKeys_link (vps a List.mem_cons_self) (vps b (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ih (fun q hq => vps q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))) p htail

theorem pageValidKeys_collapse {α : Type*} {tag : Point → ℕ} (fb : RecordKeys.Page α)
    (ps : List (RecordKeys.Page α)) (vfb : pageValidKeys tag fb)
    (vps : ∀ p ∈ ps, pageValidKeys tag p) :
    pageValidKeys tag (RecordKeys.Page.collapse fb ps).ret := by
  induction ps using RecordKeys.Page.collapse.induct fb with
  | case1 => simpa [RecordKeys.Page.collapse] using vfb
  | case2 a => simpa [RecordKeys.Page.collapse] using vps a List.mem_cons_self
  | case3 a b xs pass ih =>
    simp only [RecordKeys.Page.collapse]
    exact ih (pageValidKeys_pairs (a :: b :: xs) vps)

theorem pageValidKeys_build {α : Type*} {tag : Point → ℕ}
    (fb : RecordKeys.Item α) (xs : List (RecordKeys.Item α))
    (vfb : (∀ r ∈ fb.lo.origin, r.Valid tag) ∧ (∀ r ∈ fb.hi.origin, r.Valid tag))
    (vxs : ∀ e ∈ xs, (∀ r ∈ e.lo.origin, r.Valid tag) ∧ (∀ r ∈ e.hi.origin, r.Valid tag)) :
    pageValidKeys tag (RecordKeys.Page.build fb xs).ret := by
  apply pageValidKeys_collapse (.tip fb) (xs.map .tip) vfb
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact vxs e he

theorem pageValidKeys_items {α : Type*} {tag : Point → ℕ} {p : RecordKeys.Page α}
    (vp : pageValidKeys tag p) :
    ∀ e ∈ pageItems p, (∀ r ∈ e.lo.origin, r.Valid tag) ∧ (∀ r ∈ e.hi.origin, r.Valid tag) := by
  induction p with
  | tip e => intro e' he; simp only [pageItems, List.mem_singleton] at he; exact he ▸ vp
  | fork _ _ _ _ l r il ir =>
    intro e' he; simp only [pageItems, List.mem_append] at he
    exact he.elim (il vp.2.2.2.2.1 e') (ir vp.2.2.2.2.2 e')

theorem pageValidKeys_seek {α : Type*} {tag : Point → ℕ} (x : RecordKeys.Key) (p : RecordKeys.Page α)
    (vp : pageValidKeys tag p) (fs : List (RecordKeys.Page.Frame α))
    (vfs : ∀ f ∈ fs, match f with | .left r => pageValidKeys tag r | .right l => pageValidKeys tag l) :
    ∀ f ∈ (RecordKeys.Page.seek x p fs).ret.1.path,
      match f with | .left r => pageValidKeys tag r | .right l => pageValidKeys tag l := by
  induction p generalizing fs with
  | tip _ => exact vfs
  | fork _ _ _ _ l r il ir =>
    simp only [RecordKeys.Page.seek]
    split
    · refine il vp.2.2.2.2.1 (.left r :: fs) fun f hf => ?_
      rcases List.mem_cons.mp hf with rfl | hm
      · exact vp.2.2.2.2.2
      · exact vfs f hm
    · refine ir vp.2.2.2.2.2 (.right l :: fs) fun f hf => ?_
      rcases List.mem_cons.mp hf with rfl | hm
      · exact vp.2.2.2.2.1
      · exact vfs f hm

theorem treeValidKeys_entry {tag : Point → ℕ} {h : ℕ} {t : RecordKeys.Tree h}
    (vt : treeValidKeys tag h t) :
    (∀ r ∈ (RecordKeys.entry h t).lo.origin, r.Valid tag) ∧
    (∀ r ∈ (RecordKeys.entry h t).hi.origin, r.Valid tag) := by
  cases h with
  | zero => exact ⟨vt, vt⟩
  | succ h => exact ⟨pageValidKeys_low vt.1, pageValidKeys_high vt.1⟩

/-- Time bounds for `Page.seek`, `Page.close`, `Page.collect`, and `Store.repair`. -/
theorem page_seek_ret2_pos {α : Type*} (x : RecordKeys.Key) (p : RecordKeys.Page α)
    (fs : List (RecordKeys.Page.Frame α)) :
    1 ≤ (RecordKeys.Page.seek x p fs).ret.2 := by
  induction p generalizing fs with
  | tip _ => simp [RecordKeys.Page.seek]
  | fork _ _ _ _ l r il ir =>
    simp only [RecordKeys.Page.seek]
    split
    · have := il (.left r :: fs); omega
    · have := ir (.right l :: fs); omega

theorem page_seek_ret2_le_time {α : Type*} (x : RecordKeys.Key) (p : RecordKeys.Page α)
    (fs : List (RecordKeys.Page.Frame α)) :
    (RecordKeys.Page.seek x p fs).ret.2 ≤ (RecordKeys.Page.seek x p fs).time := by
  induction p generalizing fs with
  | tip _ => simp [RecordKeys.Page.seek]
  | fork _ _ _ _ l r il ir =>
    simp only [RecordKeys.Page.seek]
    split
    · have := il (.left r :: fs); omega
    · have := ir (.right l :: fs); omega

theorem page_close_time {α : Type*} (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α) :
    (RecordKeys.Page.close fs p).time = 5 * fs.length + 1 := by
  induction fs generalizing p with
  | nil => rfl
  | cons f rest ih =>
    simp only [RecordKeys.Page.close, List.length_cons, ih]
    omega

theorem page_collect_time_ge {α : Type*} (p : RecordKeys.Page α) (acc : List (RecordKeys.Item α)) :
    (pageItems p).length ≤ (RecordKeys.Page.collect p acc).time := by
  induction p generalizing acc with
  | tip _ => simp [pageItems, RecordKeys.Page.collect]
  | fork _ _ _ _ l r il ir =>
    simp only [pageItems, RecordKeys.Page.collect, List.length_append]
    have h1 := il (RecordKeys.Page.collect r acc).ret
    have h2 := ir acc
    omega

theorem store_repair_time_one {α : Type*} (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (a : RecordKeys.Item α) :
    (st.repair g focus (.one a)).time = 5 * focus.path.length + 3 := by
  simp [RecordKeys.Store.repair, page_close_time]

theorem store_repair_time_two_ge {α : Type*} (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (a b : RecordKeys.Item α)
    (hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir)
    (har : st.arity = (pageItems st.dir).length) :
    5 * focus.path.length + (st.arity + 1) + 10 ≤ (st.repair g focus (.two a b)).time := by
  let q := RecordKeys.Page.close focus.path (RecordKeys.Page.link (.tip a) (.tip b))
  have hqLen : (pageItems q.ret).length = st.arity + 1 := by
    obtain ⟨pre, post, h1, h2⟩ :=
      pageItems_close focus.path (.tip focus.entry) (RecordKeys.Page.link (.tip a) (.tip b))
    rw [hclose] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    have hpi : (pageItems (RecordKeys.Page.link (.tip a) (.tip b))).length = 2 := rfl
    have htip : (pageItems (.tip focus.entry)).length = 1 := rfl
    simp only [List.length_append, hpi, htip] at hl1 hl2
    dsimp only [q]; omega
  have hqt : q.time = 5 * focus.path.length + 1 := page_close_time ..
  have hct : st.arity + 1 ≤ (RecordKeys.Page.collect q.ret []).time :=
    hqLen ▸ page_collect_time_ge q.ret []
  simp only [RecordKeys.Store.repair]
  split <;> dsimp only [q] at hqt hct ⊢ <;> omega

theorem publish_append (m : ℕ → RecordKeys.Site) (xs ys : List RecordKeys.Site) :
    RecordKeys.publish m (xs ++ ys) = RecordKeys.publish (RecordKeys.publish m ys) xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp [RecordKeys.publish, ih]

theorem publish_unused (m : ℕ → RecordKeys.Site) (xs : List RecordKeys.Site) {u : ℕ}
    (hu : ∀ z ∈ xs, z.addr ≠ u) :
    RecordKeys.publish m xs u = m u := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [RecordKeys.publish]
    rw [Function.update_of_ne (Ne.symm (hu z List.mem_cons_self))]
    exact ih (fun w hw => hu w (List.mem_cons_of_mem _ hw))

/-- Exact cell count of any `PageTree`: `S.card = 8 * (pageItems p).length - 5`. -/
theorem pageTree_card_eq {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) :
    S.card + 5 = 8 * (pageItems p).length := by
  induction ht with
  | @tip _ nd loA hiA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hneLH hneTL hneTH =>
    have hc : ({nd, loA, hiA} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hneTL, hneTH]),
        Finset.card_insert_of_notMem (by simp [hneLH]), Finset.card_singleton]
    simp [pageItems, hc]
  | fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdisLR hc5 hdisTop il ir =>
    rw [Finset.card_union_of_disjoint hdisTop, Finset.card_union_of_disjoint hdisLR, hc5]
    simp only [pageItems, List.length_append]
    have hl := pageItems_nonempty ‹_›
    have hr := pageItems_nonempty ‹_›
    have hlp : 1 ≤ (pageItems ‹_›).length := List.length_pos_iff.mpr hl
    have hrp : 1 ≤ (pageItems ‹_›).length := List.length_pos_iff.mpr hr
    omega

theorem pageTree_items_le_card {α} {childAddr : α → ℕ} {tickets pg p root S}
    (ht : PageTree childAddr tickets pg p root S) :
    (pageItems p).length ≤ S.card := by
  have h1 := pageTree_card_eq ht
  have h2 : 1 ≤ (pageItems p).length := List.length_pos_iff.mpr (pageItems_nonempty p)
  omega

theorem pageTree_congr_childAddr {α} {f1 f2 : α → ℕ} {tickets pg p root S}
    (ht : PageTree f1 tickets pg p root S)
    (heq : ∀ ch ∈ pageItems p, f1 ch.data = f2 ch.data) :
    PageTree f2 tickets pg p root S := by
  induction ht with
  | @tip e nd loA hiA ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi h1' h2' h3' =>
    have hf : f1 e.data = f2 e.data := heq e (by simp [pageItems])
    exact .tip ndRow hlk h0 h1 (hf ▸ h2) h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi h1' h2' h3'
  | fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb _ _ hdisLR hc5 hdisTop il ir =>
    exact .fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb
      (il (fun ch hc => heq ch (by simp [pageItems, hc])))
      (ir (fun ch hc => heq ch (by simp [pageItems, hc])))
      hdisLR hc5 hdisTop

theorem pageAt12_congr_childAddr {α} {f1 f2 : α → ℕ} {tickets pg p root arenaW arenaList}
    (hp : PageAt12 f1 tickets pg p root arenaW arenaList)
    (heq : ∀ ch ∈ pageItems p, f1 ch.data = f2 ch.data) :
    PageAt12 f2 tickets pg p root arenaW arenaList :=
  ⟨pageTree_congr_childAddr hp.tree heq, hp.keys, hp.nodup, hp.spine, hp.head⟩

theorem seekStack_congr_childAddr {α} {f1 f2 : α → ℕ} {tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet}
    (hs : SeekStack f1 tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet)
    (heq : ∀ f ∈ frames, match f with
      | .left r => ∀ ch ∈ pageItems r, f1 ch.data = f2 ch.data
      | .right l => ∀ ch ∈ pageItems l, f1 ch.data = f2 ch.data) :
    SeekStack f2 tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet := by
  induction hs with
  | nil => exact .nil
  | cons_left ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop _ ih =>
    exact .cons_left ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb
      (pageTree_congr_childAddr hr (heq _ List.mem_cons_self)) hdisLR hc5 hdisTop
      (ih (fun f hf => heq f (List.mem_cons_of_mem _ hf)))
  | cons_right ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop _ ih =>
    exact .cons_right ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb
      (pageTree_congr_childAddr hl (heq _ List.mem_cons_self)) hdisLR hc5 hdisTop
      (ih (fun f hf => heq f (List.mem_cons_of_mem _ hf)))

/-- Every frame in a `SeekStack` accounts for at least 5 distinct cells in `topSet` outside `curSet`. -/
theorem seekStack_len_le_card {α} {childAddr : α → ℕ} {tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet}
    (hs : SeekStack childAddr tickets pg stkRows curNd curSet curP stkW stkAddrs frames topNd topSet) :
    5 * frames.length + curSet.card ≤ topSet.card := by
  induction hs with
  | nil => simp
  | cons_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdisLR hc5 hdisTop _ ih =>
    rw [Finset.card_union_of_disjoint hdisTop, Finset.card_union_of_disjoint hdisLR, hc5] at ih
    simp only [List.length_cons]; omega
  | cons_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdisLR hc5 hdisTop _ ih =>
    rw [Finset.card_union_of_disjoint hdisTop, Finset.card_union_of_disjoint hdisLR, hc5] at ih
    simp only [List.length_cons]; omega

end PureComb

/-! ### 2. Typed Zipper (`AscentPath`) & Equivalence with `RecordKeys.growWrites` -/

section Zipper

/-- Typed top-down zipper from a subtree `(h, cur)` up to the root `(hRoot, tRoot)`. -/
inductive AscentPath : ∀ (h : ℕ), RecordKeys.Tree h → ∀ (hRoot : ℕ), RecordKeys.Tree hRoot → Type
  | top {h : ℕ} {t : RecordKeys.Tree h} : AscentPath h t h t
  | step {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
      (u : ℕ) (st : RecordKeys.Store (RecordKeys.Tree h))
      (focus : RecordKeys.Page.Focus (RecordKeys.Tree h))
      (hcur : focus.entry.data = cur)
      (hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir)
      (up : AscentPath (h + 1) (u, st) hRoot tRoot) :
      AscentPath h cur hRoot tRoot

/-- Parent node ID of the focused subtree (`rootPar` when at `.top`). -/
def AscentPath.parentOf (rootPar : ℕ) :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot},
      AscentPath h cur hRoot tRoot → ℕ
  | _, _, _, _, .top => rootPar
  | _, _, _, _, .step u _ _ _ _ _ => u

/-- Items in the sibling subtrees of a single `Page.Frame`. -/
def frameItems {α : Type*} : RecordKeys.Page.Frame α → List (RecordKeys.Item α)
  | .left r => pageItems r
  | .right l => pageItems l

/-- Node IDs strictly outside the focused subtree along an `AscentPath`. -/
def AscentPath.outsideNodes :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot},
      AscentPath h cur hRoot tRoot → List ℕ
  | _, _, _, _, .top => []
  | h, _, _, _, .step u _ focus _ _ up =>
      u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data))) ++
        up.outsideNodes

/-- Node IDs in a `Growth (RecordKeys.Tree h)`. -/
def growthNodes (h : ℕ) : Growth (RecordKeys.Tree h) → List ℕ
  | .one a => treeNodes h a
  | .two a b => treeNodes h a ++ treeNodes h b

/-- Pure bottom-up replay of `RecordKeys.growWrites` from height `h` up to `hRoot`. -/
def AscentPath.replay (g rootPar : ℕ) :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot},
      AscentPath h cur hRoot tRoot → RecordKeys.Batch h → List RecordKeys.Site →
      TimeM ℕ (RecordKeys.Batch hRoot × List RecordKeys.Site)
  | _, _, _, _, .top, b, ws => ⟨(b, ws), 0⟩
  | h, _, _, _, .step u st focus _ _ up, b, ws =>
      let rep := st.repair g focus (b.result.map (RecordKeys.entry h))
      let b' := RecordKeys.attach u (up.parentOf rootPar) b rep.ret
      let ws' := RecordKeys.writeRoots (h + 1) b'.result ws
      let rest := up.replay g rootPar b' ws'
      ⟨rest.ret, rep.time + 21 + rest.time⟩

/-- Top-down descent from `(h, cur)` to a leaf `(0, leaf)`, recording the full `AscentPath`
and total `Page.seek` time. -/
def AscentPath.descend (x : RecordKeys.Key) :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot},
      treePageLinked h cur → AscentPath h cur hRoot tRoot →
      Σ leaf : RecordKeys.Tree 0, AscentPath 0 leaf hRoot tRoot × ℕ
  | 0, _, cur, _, _, path => ⟨cur, path, 0⟩
  | h + 1, _, cur, _, hlnk, path =>
      let p := RecordKeys.Page.seek x cur.2.dir []
      have hclose : (RecordKeys.Page.close p.ret.1.path (.tip p.ret.1.entry)).ret = cur.2.dir :=
        page_close_seek x cur.2.dir hlnk.1 []
      have hmem : p.ret.1.entry ∈ pageItems cur.2.dir := by
        obtain ⟨pre, post, h1, _⟩ := pageItems_close p.ret.1.path (.tip p.ret.1.entry) (.tip p.ret.1.entry)
        rw [hclose] at h1; rw [h1]; simp [pageItems]
      let childLnk : treePageLinked h p.ret.1.entry.data := hlnk.2 p.ret.1.entry hmem
      let next := AscentPath.descend x childLnk (.step cur.1 cur.2 p.ret.1 rfl hclose path)
      ⟨next.1, next.2.1, p.time + next.2.2⟩

/-- Exact algebraic equivalence between recursive `RecordKeys.growWrites` and
two-phase `AscentPath.descend` + `initial` + `AscentPath.replay`! -/
theorem AscentPath.descend_replay_eq (g rootPar fresh : ℕ) (x : RecordKeys.Key) :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
      (hlnk : treePageLinked h cur) (path : AscentPath h cur hRoot tRoot),
      let d := path.descend x hlnk
      let cmp := RecordKeys.test (.key x) (.key d.1.2)
      let lg0 := RecordKeys.initial x d.1 fresh cmp.ret
      let z := RecordKeys.growWrites g x (path.parentOf rootPar) fresh h cur
      let repLeaf := d.2.1.replay g rootPar lg0.batch lg0.writes
      let repCur := path.replay g rootPar z.ret.batch z.ret.writes
      repLeaf.ret = repCur.ret ∧
      d.2.2 + cmp.time + lg0.clock + repLeaf.time = z.time + repCur.time := by
  intro h
  induction h with
  | zero =>
    intro hRoot cur tRoot hlnk path
    simp [AscentPath.descend, RecordKeys.growWrites]
  | succ h ih =>
    intro hRoot cur tRoot hlnk path
    rcases cur with ⟨u, st⟩
    dsimp only [AscentPath.descend, RecordKeys.growWrites]
    let p := RecordKeys.Page.seek x st.dir []
    have hclose : (RecordKeys.Page.close p.ret.1.path (.tip p.ret.1.entry)).ret = st.dir :=
      page_close_seek x st.dir hlnk.1 []
    have hmem : p.ret.1.entry ∈ pageItems st.dir := by
      obtain ⟨pre, post, h1, _⟩ := pageItems_close p.ret.1.path (.tip p.ret.1.entry) (.tip p.ret.1.entry)
      rw [hclose] at h1; rw [h1]; simp [pageItems]
    let stepPath : AscentPath h p.ret.1.entry.data hRoot tRoot :=
      .step u st p.ret.1 rfl hclose path
    have hih := ih (hlnk.2 p.ret.1.entry hmem) stepPath
    change _ ∧ _ at hih
    dsimp only [p, stepPath, AscentPath.parentOf, AscentPath.replay] at hih ⊢
    refine ⟨hih.1, ?_⟩
    omega

/-- Specialization to `.top`: `growWrites` equals `descend` + `initial` + `replay`. -/
theorem growWrites_eq_descent_replay (g rootPar fresh : ℕ) (x : RecordKeys.Key)
    {hRoot : ℕ} {tRoot : RecordKeys.Tree hRoot} (hlnk : treePageLinked hRoot tRoot) :
    let d := (AscentPath.top (t := tRoot)).descend x hlnk
    let cmp := RecordKeys.test (.key x) (.key d.1.2)
    let lg0 := RecordKeys.initial x d.1 fresh cmp.ret
    let rep := d.2.1.replay g rootPar lg0.batch lg0.writes
    let z := RecordKeys.growWrites g x rootPar fresh hRoot tRoot
    rep.ret = (z.ret.batch, z.ret.writes) ∧
    d.2.2 + cmp.time + lg0.clock + rep.time = z.time := by
  have h := AscentPath.descend_replay_eq g rootPar fresh x hlnk (.top (t := tRoot))
  simpa [AscentPath.parentOf, AscentPath.replay] using h

/-- Splitting `pageItems (Page.close fs (.tip e)).ret` into `e` plus all sibling `frameItems`. -/
theorem pageItems_close_perm {α : Type*} (fs : List (RecordKeys.Page.Frame α))
    (p : RecordKeys.Page α) :
    (pageItems (RecordKeys.Page.close fs p).ret).Perm
      (fs.flatMap frameItems ++ pageItems p) := by
  induction fs generalizing p with
  | nil => simp [RecordKeys.Page.close]
  | cons f rest ih =>
    simp only [RecordKeys.Page.close, List.flatMap_cons, List.append_assoc]
    cases f with
    | left r =>
      have h1 := ih (RecordKeys.Page.link p r)
      simp only [RecordKeys.Page.link, pageItems] at h1
      refine h1.trans ?_
      change (rest.flatMap frameItems ++ (pageItems p ++ pageItems r)).Perm
        (pageItems r ++ (rest.flatMap frameItems ++ pageItems p))
      rw [← List.append_assoc]
      exact List.perm_append_comm.trans (by simp)
    | right l =>
      have h1 := ih (RecordKeys.Page.link l p)
      simp only [RecordKeys.Page.link, pageItems] at h1
      refine h1.trans ?_
      change (rest.flatMap frameItems ++ (pageItems l ++ pageItems p)).Perm
        (pageItems l ++ (rest.flatMap frameItems ++ pageItems p))
      rw [← List.append_assoc]
      exact (List.perm_append_comm.append_right (pageItems p)).trans (by simp)

/-- `treeNodes hRoot tRoot` is a permutation of `up.outsideNodes ++ treeNodes h cur`. -/
theorem AscentPath.treeNodes_perm :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
      (up : AscentPath h cur hRoot tRoot),
      (treeNodes hRoot tRoot).Perm (up.outsideNodes ++ treeNodes h cur)
  | _, _, _, _, .top => by simp [AscentPath.outsideNodes]
  | h, _, cur, _, .step u st focus hcur hclose up => by
    have hih := up.treeNodes_perm
    have hpItems : (pageItems st.dir).Perm (focus.path.flatMap frameItems ++ [focus.entry]) := by
      rw [← hclose]
      exact pageItems_close_perm focus.path (.tip focus.entry)
    have hflat : ((pageItems st.dir).flatMap (fun c => treeNodes h c.data)).Perm
        ((focus.path.flatMap frameItems ++ [focus.entry]).flatMap (fun c => treeNodes h c.data)) :=
      hpItems.flatMap (fun _ _ => List.Perm.refl _)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_assoc, hcur] at hflat
    have hstep : (treeNodes (h + 1) (u, st)).Perm
        (u :: focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++
          treeNodes h cur) := by
      simp only [treeNodes, List.cons_append]
      exact List.Perm.cons u hflat
    have hcomb := hih.trans (List.Perm.append_left up.outsideNodes hstep)
    simp only [AscentPath.outsideNodes, List.cons_append, List.append_assoc]
    refine hcomb.trans ?_
    have h1 : (up.outsideNodes ++
        (u :: focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)))).Perm
        (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++
          up.outsideNodes)) :=
      List.perm_append_comm.trans (by simp [List.cons_append])
    have h2 := h1.append_right (treeNodes h cur)
    simpa only [List.append_assoc, List.cons_append] using h2

theorem AscentPath.nodup_outside_and_cur
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    (up : AscentPath h cur hRoot tRoot) (hnd : (treeNodes hRoot tRoot).Nodup) :
    (up.outsideNodes ++ treeNodes h cur).Nodup :=
  (up.treeNodes_perm.nodup_iff).mp hnd

theorem AscentPath.mem_outside_or_cur
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    (up : AscentPath h cur hRoot tRoot) (v : ℕ) :
    v ∈ treeNodes hRoot tRoot ↔ v ∈ up.outsideNodes ∨ v ∈ treeNodes h cur := by
  rw [up.treeNodes_perm.mem_iff, List.mem_append]

end Zipper

/-! ### 3. Physical Representation Predicates for `putLive` -/

section PhysPreds
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Physical tree-stack + per-level `SeekStack` chain built by `putDescend` and popped
during `putAscend`. Every cell in `stkRows` is disjoint from `owned` and `frame`. -/
inductive AscentStack (addr : ℕ → ℕ) (pgSlot : ℕ → PageSlot) (tickets : Rows 12) :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot},
      Rows 12 → Word → AscentPath h cur hRoot tRoot → Prop
  | top {h : ℕ} {t : RecordKeys.Tree h} :
      AscentStack addr pgSlot tickets ∅ .nil (AscentPath.top (t := t))
  | step {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
      {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)}
      {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
      {hcur : focus.entry.data = cur}
      {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
      {up : AscentPath (h + 1) (u, st) hRoot tRoot}
      {sf tipNd : ℕ} {tipSet : Finset ℕ} {sfRow : Fin 12 → Word}
      {pgStkRows restStkRows : Rows 12} {pgStkW prevSfW : Word} {pgStkAddrs : List ℕ}
      (hsfRow : sfRow 0 = .ptr (addr u) ∧ sfRow 1 = .ptr tipNd ∧
        sfRow 2 = pgStkW ∧ sfRow 3 = prevSfW)
      (hsfDisPg : sf ∉ pgStkRows.keys)
      (hsfDisRest : sf ∉ restStkRows.keys)
      (hdisPgRest : pgStkRows.Disjoint restStkRows)
      (hpgStkKeys : pgStkRows.keys = pgStkAddrs.toFinset)
      (htip : PageTree (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows (.tip focus.entry) tipNd tipSet)
      (hpgStk : SeekStack (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows pgStkRows
        tipNd tipSet (.tip focus.entry) pgStkW pgStkAddrs focus.path
        (pgSlot u).root (pgSlot u).arenaList.toFinset)
      (hrest : AscentStack addr pgSlot tickets restStkRows prevSfW up) :
      AscentStack addr pgSlot tickets
        (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)) (.ptr sf)
        (AscentPath.step u st focus hcur hclose up)

theorem AscentStack.congr_nodes {addr addr' : ℕ → ℕ} {pgSlot pgSlot' : ℕ → PageSlot} {tickets : Rows 12}
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {stkRows : Rows 12} {stkW : Word} {up : AscentPath h cur hRoot tRoot}
    (hs : AscentStack addr pgSlot tickets stkRows stkW up)
    (haddr : ∀ v ∈ up.outsideNodes, addr' v = addr v)
    (hcurAddr : addr' (nodeId h cur) = addr (nodeId h cur))
    (hpg : ∀ v ∈ up.outsideNodes, pgSlot' v = pgSlot v) :
    AscentStack addr' pgSlot' tickets stkRows stkW up := by
  induction hs with
  | top => exact .top
  | @step h0 hRoot0 cur0 tRoot0 u st focus hcur hclose up0 sf tipNd tipSet sfRow
      pgStkRows restStkRows pgStkW prevSfW pgStkAddrs
      hsfRow hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk _ ih =>
    have huOut : u ∈ (AscentPath.step u st focus hcur hclose up0).outsideNodes :=
      List.mem_cons_self
    have haddrU : addr' u = addr u := haddr u huOut
    have hpgU : pgSlot' u = pgSlot u := hpg u huOut
    have haddrRest : ∀ v ∈ up0.outsideNodes, addr' v = addr v := fun v hv =>
      haddr v (List.mem_cons_of_mem _ (List.mem_append_right _ hv))
    have hpgRest : ∀ v ∈ up0.outsideNodes, pgSlot' v = pgSlot v := fun v hv =>
      hpg v (List.mem_cons_of_mem _ (List.mem_append_right _ hv))
    have hframeAddr : ∀ f ∈ focus.path, match f with
        | .left r => ∀ ch ∈ pageItems r, addr (nodeId h0 ch.data) = addr' (nodeId h0 ch.data)
        | .right l => ∀ ch ∈ pageItems l, addr (nodeId h0 ch.data) = addr' (nodeId h0 ch.data) := by
      intro f hf
      have hrootMem : ∀ t : RecordKeys.Tree h0, nodeId h0 t ∈ treeNodes h0 t := by
        intro t; cases h0 <;> simp [nodeId, treeNodes]
      cases f with
      | left r =>
        intro ch hch
        exact (haddr _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨.left r, hf, List.mem_flatMap.mpr ⟨ch, hch, hrootMem ch.data⟩⟩)))).symm
      | right l =>
        intro ch hch
        exact (haddr _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨.right l, hf, List.mem_flatMap.mpr ⟨ch, hch, hrootMem ch.data⟩⟩)))).symm
    have htip' : PageTree (fun ch => addr' (nodeId h0 ch)) tickets (pgSlot' u).rows (.tip focus.entry) tipNd tipSet := by
      rw [hpgU]
      refine pageTree_congr_childAddr htip fun ch hch => ?_
      simp only [pageItems, List.mem_singleton] at hch
      subst hch; rw [hcur]; exact hcurAddr.symm
    have hpgStk' : SeekStack (fun ch => addr' (nodeId h0 ch)) tickets (pgSlot' u).rows pgStkRows
        tipNd tipSet (.tip focus.entry) pgStkW pgStkAddrs focus.path
        (pgSlot' u).root (pgSlot' u).arenaList.toFinset := by
      rw [hpgU]
      refine seekStack_congr_childAddr hpgStk fun f hf => ?_
      cases f with
      | left r => exact hframeAddr (.left r) hf
      | right l => exact hframeAddr (.right l) hf
    exact .step ⟨haddrU.symm ▸ hsfRow.1, hsfRow.2⟩ hsfDisPg hsfDisRest hdisPgRest hpgStkKeys
      htip' hpgStk' (ih haddrRest haddrU hpgRest)

/-- Total cells in `stkRows` is bounded by the sum of `(pgSlot u).rows.keys.card` over ancestors. -/
theorem AscentStack.card_le_sum {addr : ℕ → ℕ} {pgSlot : ℕ → PageSlot} {tickets : Rows 12}
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {stkRows : Rows 12} {stkW : Word} {up : AscentPath h cur hRoot tRoot}
    (hs : AscentStack addr pgSlot tickets stkRows stkW up)
    (hnd : up.outsideNodes.Nodup)
    (hpgKeys : ∀ u ∈ up.outsideNodes, (pgSlot u).rows.keys = (pgSlot u).arenaList.toFinset) :
    stkRows.keys.card ≤ ∑ u ∈ up.outsideNodes.toFinset, (pgSlot u).rows.keys.card := by
  induction hs with
  | top => simp [AscentPath.outsideNodes]
  | @step h0 hRoot0 cur0 tRoot0 u st focus hcur hclose up0 sf tipNd tipSet sfRow
      pgStkRows restStkRows pgStkW prevSfW pgStkAddrs
      _ hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk _ ih =>
    simp only [AscentPath.outsideNodes, List.cons_append] at hnd hpgKeys ⊢
    obtain ⟨huNotRest, hrestNd⟩ := List.nodup_cons.mp hnd
    have hupNd : up0.outsideNodes.Nodup := (List.nodup_append.mp hrestNd).2.1
    have hih := ih hupNd (fun v hv => hpgKeys v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
    have hdis1 : (Finmap.singleton sf sfRow).Disjoint (pgStkRows ∪ restStkRows) := by
      intro x hx1 hx2
      have hxeq : x = sf := Finset.mem_singleton.mp (Finmap.keys_singleton .. ▸ Finmap.mem_keys.mpr hx1)
      subst hxeq
      exact (Finmap.mem_union.mp hx2).elim
        (fun hm => hsfDisPg (Finmap.mem_keys.mpr hm))
        (fun hm => hsfDisRest (Finmap.mem_keys.mpr hm))
    have hcardStk : (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)).keys.card =
        1 + pgStkAddrs.length + restStkRows.keys.card := by
      rw [rows_union_card hdis1, rows_union_card hdisPgRest, Finmap.keys_singleton, Finset.card_singleton,
        hpgStkKeys, List.toFinset_card_of_nodup hpgStk.meta_.1]
      omega
    have hlenLe : 1 + pgStkAddrs.length ≤ (pgSlot u).rows.keys.card := by
      have h1 := seekStack_len_le_card hpgStk
      have h2 : pgStkAddrs.length = focus.path.length := hpgStk.meta_.2.1
      have h3 : 1 ≤ tipSet.card := Finset.card_pos.mpr ⟨tipNd, htip.root_mem⟩
      rw [hpgKeys u List.mem_cons_self]
      omega
    have huNotUp : u ∉ up0.outsideNodes.toFinset := fun hm =>
      huNotRest (List.mem_append_right _ (List.mem_toFinset.mp hm))
    have hsub : insert u up0.outsideNodes.toFinset ⊆
        (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h0 c.data)) ++
          up0.outsideNodes)).toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxUp
      · exact List.mem_toFinset.mpr List.mem_cons_self
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_toFinset.mp hxUp)))
    have hsumLe := Finset.sum_le_sum_of_subset (f := fun v => (pgSlot v).rows.keys.card) hsub
    rw [Finset.sum_insert huNotUp] at hsumLe
    omega

/-- Physical invariants for every ancestor node and untouched sibling subtree along `up`. -/
def AscentNodesOk (c : Registry.Native.Directory) (addr loExt hiExt : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (tag : Point → ℕ) (tickets owned : Rows 12)
    (extents : ℕ → RecordKeys.Site) :
    ∀ {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot},
      AscentPath h cur hRoot tRoot → Prop
  | _, _, _, _, .top => True
  | h, _, _, _, .step u st focus _ _ up =>
      NodeAt12 c addr loExt hiExt tickets owned u (.ptr (pgSlot u).root) (pgSlot u).arenaW
        st.arity st.dir.low st.dir.high ∧
      st.arity = (pageItems st.dir).length ∧
      extents u = RecordKeys.self (h + 1) (u, st) ∧
      pageLinked st.dir ∧
      pageValidKeys tag st.dir ∧
      PageAt12 (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows st.dir
        (pgSlot u).root (pgSlot u).arenaW (pgSlot u).arenaList ∧
      (∀ i row, (pgSlot u).rows.lookup i = some row → owned.lookup i = some row) ∧
      (∀ f ∈ focus.path, ∀ ch ∈ frameItems f,
        ch.lo = (RecordKeys.entry h ch.data).lo ∧
        ch.hi = (RecordKeys.entry h ch.data).hi ∧
        treePageLinked h ch.data ∧
        treeValidKeys tag h ch.data ∧
        TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h ch.data) ∧
      AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up

theorem AscentNodesOk.mono
    {c c' : Registry.Native.Directory} {addr addr' loExt loExt' hiExt hiExt' : ℕ → ℕ}
    {pgSlot pgSlot' : ℕ → PageSlot} {tag : Point → ℕ}
    {tickets owned owned' : Rows 12} {extents extents' : ℕ → RecordKeys.Site}
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {up : AscentPath h cur hRoot tRoot}
    (hok : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up)
    (hc : ∀ v ∈ up.outsideNodes, c'.nodes.address (.head v) = c.nodes.address (.head v))
    (haddr : ∀ v ∈ up.outsideNodes, addr' v = addr v)
    (hcurAddr : addr' (nodeId h cur) = addr (nodeId h cur))
    (hlo : ∀ v ∈ up.outsideNodes, loExt' v = loExt v)
    (hhi : ∀ v ∈ up.outsideNodes, hiExt' v = hiExt v)
    (hpg : ∀ v ∈ up.outsideNodes, pgSlot' v = pgSlot v)
    (hext : ∀ v ∈ up.outsideNodes, extents' v = extents v)
    (hown : ∀ v ∈ up.outsideNodes,
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i) :
    AscentNodesOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' extents' up := by
  induction up with
  | top => trivial
  | @step h0 hRoot0 cur0 tRoot0 u st focus hcur hclose up0 ih =>
    obtain ⟨hn, har, hextU, hlnkU, hvalU, hpgAt, hpgSub, hsibs, hupOk⟩ := hok
    have huOut : u ∈ (AscentPath.step u st focus hcur hclose up0).outsideNodes := List.mem_cons_self
    have hrootMem : ∀ t : RecordKeys.Tree h0, nodeId h0 t ∈ treeNodes h0 t := fun t => by
      cases h0 <;> simp [nodeId, treeNodes]
    have hchOut : ∀ ch ∈ pageItems st.dir, ∀ v ∈ treeNodes h0 ch.data,
        v ∈ (AscentPath.step u st focus hcur hclose up0).outsideNodes ∨ v ∈ treeNodes h0 cur0 := by
      intro ch hch v hv
      have hp := (pageItems_close_perm focus.path (.tip focus.entry)).mem_iff.mp (hclose.symm ▸ hch)
      simp only [List.mem_append, List.mem_flatMap, pageItems, List.mem_singleton] at hp
      rcases hp with ⟨f, hf, hchF⟩ | rfl
      · left
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hchF, hv⟩⟩))
      · right; rwa [← hcur]
    have haddrPage : ∀ ch ∈ pageItems st.dir, addr (nodeId h0 ch.data) = addr' (nodeId h0 ch.data) := by
      intro ch hch
      have hp := (pageItems_close_perm focus.path (.tip focus.entry)).mem_iff.mp (hclose.symm ▸ hch)
      simp only [List.mem_append, List.mem_flatMap, pageItems, List.mem_singleton] at hp
      rcases hp with ⟨f, hf, hchF⟩ | rfl
      · exact (haddr _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hchF, hrootMem ch.data⟩⟩)))).symm
      · rw [hcur]; exact hcurAddr.symm
    obtain ⟨hownA, hownL, hownH, hownP⟩ := hown u huOut
    obtain ⟨row, rd, r0, r3, r4, r5, r6, r7, r8, r9, r11⟩ := hn.hdr
    have hn' : NodeAt12 c' addr' loExt' hiExt' tickets owned' u (.ptr (pgSlot' u).root) (pgSlot' u).arenaW
        st.arity st.dir.low st.dir.high := by
      rw [hpg u huOut]
      refine ⟨⟨row, ?_, r0, r3, r4, ?_, ?_, r7, ?_, r9, r11⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [haddr u huOut]; exact hownA.trans rd
      · rw [hlo u huOut]; exact r5
      · rw [hhi u huOut]; exact r6
      · rw [hc u huOut]; exact r8
      · rw [hlo u huOut]; exact hn.loKey.mono hownL
      · rw [hhi u huOut]; exact hn.hiKey.mono hownH
      · rw [hlo u huOut, hhi u huOut]; exact hn.loNeHi
      · rw [hlo u huOut, haddr u huOut]; exact hn.loNeAddr
      · rw [hhi u huOut, haddr u huOut]; exact hn.hiNeAddr
    have htreeCongr : ∀ (k : ℕ) (t : RecordKeys.Tree k),
        (∀ v ∈ treeNodes k t, v ∈ (AscentPath.step u st focus hcur hclose up0).outsideNodes) →
        TreeAt12 c addr loExt hiExt pgSlot tickets owned extents k t →
        TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' k t := by
      intro k
      induction k with
      | zero =>
        intro t htSub ht
        obtain ⟨hnT, hpgT, hextT⟩ := ht
        have hv : t.1 ∈ _ := htSub t.1 List.mem_cons_self
        obtain ⟨oA, oL, oH, _⟩ := hown t.1 hv
        obtain ⟨rw0, rd0, a0, a3, a4, a5, a6, a7, a8, a9, a11⟩ := hnT.hdr
        refine ⟨⟨⟨rw0, by rw [haddr _ hv]; exact oA.trans rd0, a0, a3, a4,
            by rw [hlo _ hv]; exact a5, by rw [hhi _ hv]; exact a6, a7,
            by rw [hc _ hv]; exact a8, a9, a11⟩,
          by rw [hlo _ hv]; exact hnT.loKey.mono oL,
          by rw [hhi _ hv]; exact hnT.hiKey.mono oH,
          by rw [hlo _ hv, hhi _ hv]; exact hnT.loNeHi,
          by rw [hlo _ hv, haddr _ hv]; exact hnT.loNeAddr,
          by rw [hhi _ hv, haddr _ hv]; exact hnT.hiNeAddr⟩,
          by rw [hpg _ hv]; exact hpgT,
          (hext _ hv).trans hextT⟩
      | succ k ihk =>
        intro t htSub ht
        obtain ⟨hnT, harT, hextT, hpgAtT, hpgSubT, hchT⟩ := ht
        have hv : t.1 ∈ _ := htSub t.1 List.mem_cons_self
        obtain ⟨oA, oL, oH, oP⟩ := hown t.1 hv
        obtain ⟨rw0, rd0, a0, a3, a4, a5, a6, a7, a8, a9, a11⟩ := hnT.hdr
        have hchSub : ∀ ch ∈ pageItems t.2.dir, ∀ w ∈ treeNodes k ch.data, w ∈ _ := fun ch hch w hw =>
          htSub w (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ch, hch, hw⟩))
        have hrm : ∀ s : RecordKeys.Tree k, nodeId k s ∈ treeNodes k s := fun s => by
          cases k <;> simp [nodeId, treeNodes]
        refine ⟨by
          rw [hpg _ hv]
          exact ⟨⟨rw0, by rw [haddr _ hv]; exact oA.trans rd0, a0, a3, a4,
              by rw [hlo _ hv]; exact a5, by rw [hhi _ hv]; exact a6, a7,
              by rw [hc _ hv]; exact a8, a9, a11⟩,
            by rw [hlo _ hv]; exact hnT.loKey.mono oL,
            by rw [hhi _ hv]; exact hnT.hiKey.mono oH,
            by rw [hlo _ hv, hhi _ hv]; exact hnT.loNeHi,
            by rw [hlo _ hv, haddr _ hv]; exact hnT.loNeAddr,
            by rw [hhi _ hv, haddr _ hv]; exact hnT.hiNeAddr⟩,
          harT, (hext _ hv).trans hextT,
          by
            rw [hpg _ hv]
            exact pageAt12_congr_childAddr hpgAtT (fun ch hch => (haddr _ (hchSub ch hch _ (hrm ch.data))).symm),
          by rw [hpg _ hv]; exact fun i row rd => (oP i (Finmap.mem_of_lookup_eq_some rd)).trans (hpgSubT i row rd),
          fun ch hch => by
            obtain ⟨h1, h2, h3⟩ := hchT ch hch
            exact ⟨h1, h2, ihk ch.data (hchSub ch hch) h3⟩⟩
    refine ⟨hn', har, (hext u huOut).trans hextU, hlnkU, hvalU,
      by rw [hpg u huOut]; exact pageAt12_congr_childAddr hpgAt haddrPage,
      by rw [hpg u huOut]; exact fun i row rd => (hownP i (Finmap.mem_of_lookup_eq_some rd)).trans (hpgSub i row rd),
      fun f hf ch hch => ?_,
      ih hupOk
         (fun v hv => hc v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
         (fun v hv => haddr v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
         (haddr u huOut)
         (fun v hv => hlo v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
         (fun v hv => hhi v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
         (fun v hv => hpg v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
         (fun v hv => hext v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
         (fun v hv => hown v (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsibs f hf ch hch
    exact ⟨h1, h2, h3, h4, htreeCongr h0 ch.data (fun v hv => List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, hv⟩⟩))) h5⟩

/-- Helper: `EventChain` with a parameterized terminator word `endW` (instead of `.nil`),
used to cleanly express FIFO tail-append (`EventQueue`). -/
def EventChainTo (c : Registry.Native.Directory) (loExt hiExt : ℕ → ℕ)
    (evRows : Rows 12) (endW : Word) : Word → List RecordKeys.Event → List ℕ → Prop
  | w, [], [] => w = endW
  | w, ev :: evs, p :: ps =>
      ∃ row nextW,
        w = .ptr p ∧ evRows.lookup p = some row ∧
        row 0 = .ptr (c.nodes.address (.head ev.old)) ∧
        row 1 = .ptr (c.nodes.address (.head ev.sibling)) ∧
        row 2 = .ptr (c.nodes.address (.head ev.parent)) ∧
        row 3 = nextW ∧
        row 4 = .ptr (hiExt ev.old) ∧
        row 5 = .ptr (loExt ev.sibling) ∧
        EventChainTo c loExt hiExt evRows endW nextW evs ps
  | _, _, _ => False

theorem EventChainTo.toEventChain {c loExt hiExt evRows w evs ps}
    (h : EventChainTo c loExt hiExt evRows .nil w evs ps) :
    EventChain c loExt hiExt evRows w evs ps := by
  induction evs generalizing w ps with
  | nil => cases ps with | nil => exact h | cons _ _ => exact h.elim
  | cons ev rest ih =>
    cases ps with
    | nil => exact h.elim
    | cons p ps' =>
      obtain ⟨row, nextW, hw, hrd, r0, r1, r2, r3, r4, r5, htail⟩ := h
      exact ⟨row, nextW, hw, hrd, r0, r1, r2, r3, r4, r5, ih htail⟩

theorem EventChainTo.mono_rows {c loExt hiExt evRows evRows' endW w evs ps}
    (h : EventChainTo c loExt hiExt evRows endW w evs ps)
    (heq : ∀ p ∈ ps, evRows'.lookup p = evRows.lookup p) :
    EventChainTo c loExt hiExt evRows' endW w evs ps := by
  induction evs generalizing w ps with
  | nil => cases ps with | nil => exact h | cons _ _ => exact h.elim
  | cons ev rest ih =>
    cases ps with
    | nil => exact h.elim
    | cons p ps' =>
      obtain ⟨row, nextW, hw, hrd, r0, r1, r2, r3, r4, r5, htail⟩ := h
      exact ⟨row, nextW, hw, (heq p List.mem_cons_self).trans hrd, r0, r1, r2, r3, r4, r5,
        ih htail (fun q hq => heq q (List.mem_cons_of_mem _ hq))⟩

theorem EventChainTo.mono_dir {c c' loExt loExt' hiExt hiExt' evRows endW w evs ps}
    (h : EventChainTo c loExt hiExt evRows endW w evs ps)
    (hc : ∀ ev ∈ evs,
      c'.nodes.address (.head ev.old) = c.nodes.address (.head ev.old) ∧
      c'.nodes.address (.head ev.sibling) = c.nodes.address (.head ev.sibling) ∧
      c'.nodes.address (.head ev.parent) = c.nodes.address (.head ev.parent))
    (hhi : ∀ ev ∈ evs, hiExt' ev.old = hiExt ev.old)
    (hlo : ∀ ev ∈ evs, loExt' ev.sibling = loExt ev.sibling) :
    EventChainTo c' loExt' hiExt' evRows endW w evs ps := by
  induction evs generalizing w ps with
  | nil => cases ps with | nil => exact h | cons _ _ => exact h.elim
  | cons ev rest ih =>
    cases ps with
    | nil => exact h.elim
    | cons p ps' =>
      obtain ⟨row, nextW, hw, hrd, r0, r1, r2, r3, r4, r5, htail⟩ := h
      obtain ⟨c1, c2, c3⟩ := hc ev List.mem_cons_self
      exact ⟨row, nextW, hw, hrd, c1.symm ▸ r0, c2.symm ▸ r1, c3.symm ▸ r2, r3,
        (hhi ev List.mem_cons_self).symm ▸ r4, (hlo ev List.mem_cons_self).symm ▸ r5,
        ih htail (fun e he => hc e (List.mem_cons_of_mem _ he))
          (fun e he => hhi e (List.mem_cons_of_mem _ he))
          (fun e he => hlo e (List.mem_cons_of_mem _ he))⟩

theorem EventChainTo.append_one {c loExt hiExt evRows w pNew rowNew evNew endW evs ps}
    (h : EventChainTo c loExt hiExt evRows (.ptr pNew) w evs ps)
    (hrd : evRows.lookup pNew = some rowNew)
    (r0 : rowNew 0 = .ptr (c.nodes.address (.head evNew.old)))
    (r1 : rowNew 1 = .ptr (c.nodes.address (.head evNew.sibling)))
    (r2 : rowNew 2 = .ptr (c.nodes.address (.head evNew.parent)))
    (r3 : rowNew 3 = endW)
    (r4 : rowNew 4 = .ptr (hiExt evNew.old))
    (r5 : rowNew 5 = .ptr (loExt evNew.sibling)) :
    EventChainTo c loExt hiExt evRows endW w (evs ++ [evNew]) (ps ++ [pNew]) := by
  induction evs generalizing w ps with
  | nil =>
    cases ps with
    | nil =>
      exact ⟨rowNew, endW, h, hrd, r0, r1, r2, r3, r4, r5, rfl⟩
    | cons _ _ => exact h.elim
  | cons ev rest ih =>
    cases ps with
    | nil => exact h.elim
    | cons p ps' =>
      obtain ⟨row, nextW, hw, rd, h0, h1, h2, h3, h4, h5, htail⟩ := h
      exact ⟨row, nextW, hw, rd, h0, h1, h2, h3, h4, h5, ih htail⟩

/-- FIFO event queue with head `hdW` and tail `tlW` supporting O(1) tail-append during
bottom-up ascent and optional root-parent patching (`pend = true`) in `putRootFinish`. -/
def EventQueue (c : Registry.Native.Directory) (loExt hiExt : ℕ → ℕ)
    (evRows : Rows 12) (pend : Bool) (hdW tlW : Word)
    (evs : List RecordKeys.Event) (addrs : List ℕ) : Prop :=
  (evs = [] ∧ addrs = [] ∧ hdW = .nil ∧ tlW = .nil ∧ pend = false) ∨
  (∃ evsInit evLast addrsInit pLast rowLast,
    evs = evsInit ++ [evLast] ∧ addrs = addrsInit ++ [pLast] ∧
    tlW = .ptr pLast ∧ evRows.lookup pLast = some rowLast ∧
    rowLast 0 = .ptr (c.nodes.address (.head evLast.old)) ∧
    rowLast 1 = .ptr (c.nodes.address (.head evLast.sibling)) ∧
    rowLast 2 = (if pend then .nil else .ptr (c.nodes.address (.head evLast.parent))) ∧
    rowLast 3 = .nil ∧
    rowLast 4 = .ptr (hiExt evLast.old) ∧
    rowLast 5 = .ptr (loExt evLast.sibling) ∧
    pLast ∉ addrsInit ∧
    EventChainTo c loExt hiExt evRows (.ptr pLast) hdW evsInit addrsInit)

theorem EventQueue.empty {c loExt hiExt} :
    EventQueue c loExt hiExt ∅ false .nil .nil [] [] :=
  .inl ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EventQueue.length_eq {c loExt hiExt evRows pend hdW tlW evs addrs}
    (hq : EventQueue c loExt hiExt evRows pend hdW tlW evs addrs) :
    addrs.length = evs.length := by
  rcases hq with ⟨rfl, rfl, _⟩ | ⟨evsInit, evLast, addrsInit, pLast, _, rfl, rfl, _, _, _, _, _, _, _, _, _, hch⟩
  · rfl
  · have aux : ∀ {w es ps}, EventChainTo c loExt hiExt evRows (.ptr pLast) w es ps → ps.length = es.length := by
      intro w es ps hc
      induction es generalizing w ps with
      | nil => cases ps with | nil => rfl | cons _ _ => exact hc.elim
      | cons _ _ ih =>
        cases ps with
        | nil => exact hc.elim
        | cons _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hc; simp [ih ht]
    simp [aux hch]

theorem EventQueue.mono_dir {c c' loExt loExt' hiExt hiExt' evRows pend hdW tlW evs addrs}
    (hq : EventQueue c loExt hiExt evRows pend hdW tlW evs addrs)
    (hc : ∀ ev ∈ evs,
      c'.nodes.address (.head ev.old) = c.nodes.address (.head ev.old) ∧
      c'.nodes.address (.head ev.sibling) = c.nodes.address (.head ev.sibling) ∧
      (pend = false ∨ ev ∈ evs.dropLast → c'.nodes.address (.head ev.parent) = c.nodes.address (.head ev.parent)))
    (hhi : ∀ ev ∈ evs, hiExt' ev.old = hiExt ev.old)
    (hlo : ∀ ev ∈ evs, loExt' ev.sibling = loExt ev.sibling) :
    EventQueue c' loExt' hiExt' evRows pend hdW tlW evs addrs := by
  rcases hq with ⟨rfl, rfl, h1, h2, h3⟩ | ⟨evsInit, evLast, addrsInit, pLast, rowLast, rfl, rfl,
      htl, hrd, r0, r1, r2, r3, r4, r5, hnot, hch⟩
  · exact .inl ⟨rfl, rfl, h1, h2, h3⟩
  · right
    have hlast := hc evLast (by simp)
    have hinit : ∀ ev ∈ evsInit,
        c'.nodes.address (.head ev.old) = c.nodes.address (.head ev.old) ∧
        c'.nodes.address (.head ev.sibling) = c.nodes.address (.head ev.sibling) ∧
        c'.nodes.address (.head ev.parent) = c.nodes.address (.head ev.parent) := by
      intro ev hev
      have hm := hc ev (List.mem_append_left _ hev)
      refine ⟨hm.1, hm.2.1, hm.2.2 (.inr ?_)⟩
      rw [List.dropLast_append_of_ne_nil (by simp)]; simp [hev]
    refine ⟨evsInit, evLast, addrsInit, pLast, rowLast, rfl, rfl, htl, hrd,
      hlast.1.symm ▸ r0, hlast.2.1.symm ▸ r1, ?_, r3,
      (hhi evLast (by simp)).symm ▸ r4, (hlo evLast (by simp)).symm ▸ r5, hnot,
      hch.mono_dir hinit (fun e he => hhi e (List.mem_append_left _ he))
        (fun e he => hlo e (List.mem_append_left _ he))⟩
    cases pend with
    | true => simpa using r2
    | false => simpa [hlast.2.2 (.inl rfl)] using r2

theorem EventQueue.toEventChain_of_false {c loExt hiExt evRows hdW tlW evs addrs}
    (hq : EventQueue c loExt hiExt evRows false hdW tlW evs addrs) :
    EventChain c loExt hiExt evRows hdW evs addrs := by
  rcases hq with ⟨rfl, rfl, h1, _, _⟩ | ⟨evsInit, evLast, addrsInit, pLast, rowLast, rfl, rfl,
      _, hrd, r0, r1, r2, r3, r4, r5, _, hch⟩
  · exact h1
  · simp only [Bool.false_eq_true, ↓reduceIte] at r2
    exact (hch.append_one hrd r0 r1 r2 r3 r4 r5).toEventChain

theorem EventQueue.patchRoot_toEventChain {c loExt hiExt evRows hdW pLast evs addrs}
    (hq : EventQueue c loExt hiExt evRows true hdW (.ptr pLast) evs addrs)
    {rowLast : Fin 12 → Word} (hrd : evRows.lookup pLast = some rowLast)
    {par : ℕ} (hpar : ∀ evLast, evs.getLast? = some evLast → evLast.parent = par) :
    EventChain c loExt hiExt
      (evRows.insert pLast (Function.update rowLast 2 (.ptr (c.nodes.address (.head par)))))
      hdW evs addrs := by
  rcases hq with ⟨_, _, _, _, hp⟩ | ⟨evsInit, evLast, addrsInit, pLast', rowLast', rfl, rfl,
      htl, hrd', r0, r1, _, r3, r4, r5, hnot, hch⟩
  · cases hp
  · cases htl
    have hrEq : rowLast' = rowLast := Option.some.inj (hrd'.symm.trans hrd)
    subst rowLast'
    have hparEq : evLast.parent = par := hpar evLast (by simp)
    have hch' : EventChainTo c loExt hiExt
        (evRows.insert pLast (Function.update rowLast 2 (.ptr (c.nodes.address (.head par)))))
        (.ptr pLast) hdW evsInit addrsInit :=
      hch.mono_rows (fun q hq => Finmap.lookup_insert_of_ne _ (fun eq => hnot (eq ▸ hq)))
    refine (hch'.append_one (Finmap.lookup_insert ..)
      (by simp [r0]) (by simp [r1]) (by simp [hparEq]) (by simp [r3]) (by simp [r4]) (by simp [r5])).toEventChain

theorem EventQueue.snoc_empty {c loExt hiExt evRows}
    (_hq : EventQueue c loExt hiExt evRows false .nil .nil [] [])
    {pNew : ℕ} {rowNew : Fin 12 → Word} {evNew : RecordKeys.Event} {pend' : Bool}
    (r0 : rowNew 0 = .ptr (c.nodes.address (.head evNew.old)))
    (r1 : rowNew 1 = .ptr (c.nodes.address (.head evNew.sibling)))
    (r2 : rowNew 2 = (if pend' then .nil else .ptr (c.nodes.address (.head evNew.parent))))
    (r3 : rowNew 3 = .nil)
    (r4 : rowNew 4 = .ptr (hiExt evNew.old))
    (r5 : rowNew 5 = .ptr (loExt evNew.sibling)) :
    EventQueue c loExt hiExt (evRows.insert pNew rowNew) pend' (.ptr pNew) (.ptr pNew) [evNew] [pNew] :=
  .inr ⟨[], evNew, [], pNew, rowNew, rfl, rfl, rfl, Finmap.lookup_insert ..,
    r0, r1, r2, r3, r4, r5, List.not_mem_nil, rfl⟩

theorem EventQueue.snoc_nonempty {c loExt hiExt evRows hdW pLast evs addrs}
    (hq : EventQueue c loExt hiExt evRows false hdW (.ptr pLast) evs addrs)
    {rowLast : Fin 12 → Word} (hrdLast : evRows.lookup pLast = some rowLast)
    {pNew : ℕ} (hfresh : pNew ∉ evRows.keys)
    {rowNew : Fin 12 → Word} {evNew : RecordKeys.Event} {pend' : Bool}
    (r0 : rowNew 0 = .ptr (c.nodes.address (.head evNew.old)))
    (r1 : rowNew 1 = .ptr (c.nodes.address (.head evNew.sibling)))
    (r2 : rowNew 2 = (if pend' then .nil else .ptr (c.nodes.address (.head evNew.parent))))
    (r3 : rowNew 3 = .nil)
    (r4 : rowNew 4 = .ptr (hiExt evNew.old))
    (r5 : rowNew 5 = .ptr (loExt evNew.sibling))
    (hkeys : evRows.keys = addrs.toFinset) :
    EventQueue c loExt hiExt
      ((evRows.insert pNew rowNew).insert pLast (Function.update rowLast 3 (.ptr pNew)))
      pend' hdW (.ptr pNew) (evs ++ [evNew]) (addrs ++ [pNew]) := by
  rcases hq with ⟨_, _, _, htl, _⟩ | ⟨evsInit, evLast, addrsInit, pLast', rowLast', rfl, rfl,
      htl, hrd', l0, l1, l2, _, l4, l5, hnot, hch⟩
  · cases htl
  · cases htl
    have hrEq : rowLast' = rowLast := Option.some.inj (hrd'.symm.trans hrdLast)
    subst rowLast'
    simp only [Bool.false_eq_true, ↓reduceIte] at l2
    have hneNewLast : pNew ≠ pLast := fun eq => hfresh (eq ▸ Finmap.mem_of_lookup_eq_some hrdLast)
    have hnewNotAddrs : pNew ∉ addrsInit ++ [pLast] := fun hm =>
      hfresh (hkeys ▸ List.mem_toFinset.mpr hm)
    let evRows' := (evRows.insert pNew rowNew).insert pLast (Function.update rowLast 3 (.ptr pNew))
    have hch1 : EventChainTo c loExt hiExt evRows' (.ptr pLast) hdW evsInit addrsInit :=
      hch.mono_rows (fun q hq => by
        have hqNeLast : q ≠ pLast := fun eq => hnot (eq ▸ hq)
        have hqNeNew : q ≠ pNew := fun eq => hnewNotAddrs (List.mem_append_left _ (eq ▸ hq))
        exact (Finmap.lookup_insert_of_ne _ hqNeLast).trans (Finmap.lookup_insert_of_ne _ hqNeNew))
    have hch2 : EventChainTo c loExt hiExt evRows' (.ptr pNew) hdW (evsInit ++ [evLast]) (addrsInit ++ [pLast]) :=
      hch1.append_one (Finmap.lookup_insert ..)
        (by simp [l0]) (by simp [l1]) (by simp [l2]) (by simp) (by simp [l4]) (by simp [l5])
    have hrdNew : evRows'.lookup pNew = some rowNew :=
      (Finmap.lookup_insert_of_ne _ hneNewLast).trans (Finmap.lookup_insert ..)
    exact .inr ⟨evsInit ++ [evLast], evNew, addrsInit ++ [pLast], pNew, rowNew, rfl, rfl,
      rfl, hrdNew, r0, r1, r2, r3, r4, r5, hnewNotAddrs, hch2⟩

/-! ### 4. Structural Partition Invariant (`StructInv`) & Mid-Ascent Invariant (`MidNavRep`) -/

/-- Exact validity predicate for `b.result` at height `h`. -/
def GrowthTreeOk (c : Registry.Native.Directory) (addr loExt hiExt : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (tag : Point → ℕ) (tickets owned : Rows 12)
    (extents : ℕ → RecordKeys.Site) (h : ℕ) : Growth (RecordKeys.Tree h) → Prop
  | .one a =>
      treePageLinked h a ∧ treeValidKeys tag h a ∧
      TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h a
  | .two a b =>
      treePageLinked h a ∧ treeValidKeys tag h a ∧
      TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h a ∧
      treePageLinked h b ∧ treeValidKeys tag h b ∧
      TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h b

/-- All 22 structural / disjointness / partition / arena invariants of `NavRep S` and
`MidNavRep`, parameterized solely by the live node list `liveNodes`. Factoring this out
allows ONE unified proof of `replace_node` and `add_node` to serve `putEmpty`, `putLeaf`,
`putAscendOne`, `putAscendTwo`, and `putRootFinish` simultaneously! -/
structure StructInv (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (point : ℕ → Point) (tag : Point → ℕ)
    (tickets owned : Rows 12) (resSet lineSet : Finset ℕ) (slot : ℕ → Slot S)
    (nodeArW lineArW : Word) (nodeOrder lineOrder : List ℕ)
    (db : BucketMemory.State V) (bounds : RecordKeys.Bounds)
    (liveNodes : List ℕ) : Prop where
  bkt : BucketRep S c e addr point owned resSet slot db
  resEq : resSet = liveNodes.toFinset.image addr
  liveHeads : ∀ u, Incidence.Ref.head u ∈ c.nodes.live ↔ u ∈ liveNodes
  liveLines : ∀ i, Incidence.Ref.line i ∈ c.nodes.live ↔ i ∈ lineSet
  ticketsSub : ∀ i row, tickets.lookup i = some row → owned.lookup i = some row
  ticketsDisjFleet : Disjoint tickets.keys (fleetKeys resSet slot)
  ticketsDisjStruct : Disjoint tickets.keys
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet)
  structDisjFleet : Disjoint
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet)
    (fleetKeys resSet slot)
  ownedPartition : owned.keys \ fleetKeys resSet slot =
    tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet
  nodeOwnDisj : ∀ u ∈ liveNodes, ∀ v ∈ liveNodes, u ≠ v →
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) (nodeOwnKeys addr loExt hiExt pgSlot v)
  nodePageDisjHdr : ∀ u ∈ liveNodes,
    Disjoint {addr u, loExt u, hiExt u} (pgSlot u).rows.keys
  nodeDisjBnd : ∀ u ∈ liveNodes, ∀ i ∈ lineSet,
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) {loBnd i, hiBnd i}
  bndDisj : ∀ i ∈ lineSet, ∀ j ∈ lineSet, i ≠ j →
    Disjoint ({loBnd i, hiBnd i} : Finset ℕ) ({loBnd j, hiBnd j} : Finset ℕ)
  bndDistinct : ∀ i ∈ lineSet, loBnd i ≠ hiBnd i
  nodeDisjReg : ∀ u ∈ liveNodes, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ nodeOwnKeys addr loExt hiExt pgSlot u
  bndDisjReg : ∀ i ∈ lineSet, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ ({loBnd i, hiBnd i} : Finset ℕ)
  lineBounds : ∀ i ∈ lineSet,
    (∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
      lRow 6 = .ptr (loBnd i) ∧ lRow 7 = .ptr (hiBnd i)) ∧
    KeyOwned12 tickets owned (loBnd i) (bounds i).1 ∧
    KeyOwned12 tickets owned (hiBnd i) (bounds i).2 ∧
    PointAt12 tickets (tkAddr i) (RecordKeys.Row.ofPoint tag (point i)) ∧
    (∃ tkRow, owned.lookup (tkAddr i) = some tkRow ∧ tkRow 6 = .ptr (c.nodes.address (.line i)))
  nodeOrderPerm : nodeOrder.Nodup ∧ nodeOrder.toFinset = liveNodes.toFinset
  nodeSpine : Arena.SpineAt (F := 10) 10 owned (nodeOrder.map addr)
  nodeArHead : nodeArW = Arena.front (nodeOrder.map addr) .nil
  lineOrderPerm : lineOrder.Nodup ∧ lineOrder.toFinset = lineSet
  lineSpine : Arena.SpineAt (F := 10) 10 owned (lineOrder.map (fun i => c.nodes.address (.line i)))
  lineArHead : lineArW = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil
  freshEmpty : ∀ u, u ∉ liveNodes → db.heaps u = SecondaryStore.empty hp.toVerticalHeap

theorem navRep_toStructInv {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) :
    StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder m.db m.bounds (rootNodes m.tree.root) :=
  ⟨hn.bkt, hn.resEq, hn.liveHeads, hn.liveLines, hn.ticketsSub, hn.ticketsDisjFleet,
   hn.ticketsDisjStruct, hn.structDisjFleet, hn.ownedPartition, hn.nodeOwnDisj,
   hn.nodePageDisjHdr, hn.nodeDisjBnd, hn.bndDisj, hn.bndDistinct, hn.nodeDisjReg,
   hn.bndDisjReg, hn.lineBounds, hn.nodeOrderPerm, hn.nodeSpine, hn.nodeArHead,
   hn.lineOrderPerm, hn.lineSpine, hn.lineArHead, hn.freshEmpty⟩

theorem StructInv.toNavRep {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m liveNodes}
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder m.db m.bounds liveNodes)
    (heq : liveNodes.toFinset = (rootNodes m.tree.root).toFinset)
    (htree : RootAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents rootW m.tree.root)
    (hnd : (rootNodes m.tree.root).Nodup)
    (hfr : ∀ u ∈ rootNodes m.tree.root, u < m.tree.fresh) :
    NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m := by
  have hmem : ∀ u, u ∈ liveNodes ↔ u ∈ rootNodes m.tree.root := fun u => by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
  have hstEq : navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet =
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := by
    simp [navStructKeys, heq]
  exact ⟨hs.bkt, htree, hnd, hfr, heq ▸ hs.resEq,
    fun u => (hs.liveHeads u).trans (hmem u), hs.liveLines,
    hs.ticketsSub, hs.ticketsDisjFleet, hstEq.symm ▸ hs.ticketsDisjStruct,
    hstEq.symm ▸ hs.structDisjFleet, hstEq.symm ▸ hs.ownedPartition,
    fun u hu v hv => hs.nodeOwnDisj u ((hmem u).mpr hu) v ((hmem v).mpr hv),
    fun u hu => hs.nodePageDisjHdr u ((hmem u).mpr hu),
    fun u hu => hs.nodeDisjBnd u ((hmem u).mpr hu),
    hs.bndDisj, hs.bndDistinct,
    fun u hu => hs.nodeDisjReg u ((hmem u).mpr hu),
    hs.bndDisjReg, hs.lineBounds,
    ⟨hs.nodeOrderPerm.1, hs.nodeOrderPerm.2.trans heq⟩,
    hs.nodeSpine, hs.nodeArHead, hs.lineOrderPerm, hs.lineSpine, hs.lineArHead,
    fun u hu => hs.freshEmpty u (fun hm => hu ((hmem u).mp hm))⟩

theorem StructInv.congr_liveNodes {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds live1 live2}
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds live1)
    (heq : live1.toFinset = live2.toFinset) :
    StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds live2 := by
  have hmem : ∀ u, u ∈ live1 ↔ u ∈ live2 := fun u => by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
  have hstEq : navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot live2 lineSet =
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot live1 lineSet := by
    simp [navStructKeys, heq]
  exact ⟨hs.bkt, heq ▸ hs.resEq,
    fun u => (hs.liveHeads u).trans (hmem u), hs.liveLines,
    hs.ticketsSub, hs.ticketsDisjFleet, hstEq.symm ▸ hs.ticketsDisjStruct,
    hstEq.symm ▸ hs.structDisjFleet, hstEq.symm ▸ hs.ownedPartition,
    fun u hu v hv => hs.nodeOwnDisj u ((hmem u).mpr hu) v ((hmem v).mpr hv),
    fun u hu => hs.nodePageDisjHdr u ((hmem u).mpr hu),
    fun u hu => hs.nodeDisjBnd u ((hmem u).mpr hu),
    hs.bndDisj, hs.bndDistinct,
    fun u hu => hs.nodeDisjReg u ((hmem u).mpr hu),
    hs.bndDisjReg, hs.lineBounds,
    ⟨hs.nodeOrderPerm.1, hs.nodeOrderPerm.2.trans heq⟩,
    hs.nodeSpine, hs.nodeArHead, hs.lineOrderPerm, hs.lineSpine, hs.lineArHead,
    fun u hu => hs.freshEmpty u (fun hm => hu ((hmem u).mp hm))⟩

/-- Decompose `owned = (pgSlot u).rows ∪ ownedRest` for a live node `u`. -/
theorem StructInv.split_nodePage {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    {u : ℕ} (hu : u ∈ liveNodes)
    (hpgSub : ∀ i row, (pgSlot u).rows.lookup i = some row → owned.lookup i = some row) :
    let pgU := (pgSlot u).rows
    let ownedRest := dropKeys owned pgU.keys
    owned = pgU ∪ ownedRest ∧ pgU.Disjoint ownedRest ∧
    (∀ i row, tickets.lookup i = some row → ownedRest.lookup i = some row) ∧
    (∀ v ∈ liveNodes, ownedRest.lookup (addr v) = owned.lookup (addr v) ∧
      ownedRest.lookup (loExt v) = owned.lookup (loExt v) ∧
      ownedRest.lookup (hiExt v) = owned.lookup (hiExt v)) ∧
    (∀ v ∈ liveNodes, v ≠ u → ∀ i ∈ (pgSlot v).rows.keys, ownedRest.lookup i = owned.lookup i) ∧
    (∀ i ∈ fleetKeys resSet slot, ownedRest.lookup i = owned.lookup i) ∧
    (∀ k ref, ref ∈ c.nodes.live →
      ownedRest.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref)) ∧
    (∀ i ∈ lineSet, ownedRest.lookup (loBnd i) = owned.lookup (loBnd i) ∧
      ownedRest.lookup (hiBnd i) = owned.lookup (hiBnd i)) := by
  intro pgU ownedRest
  have hpgInStruct : pgU.keys ⊆ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_right _ hx⟩))
  have hdis : pgU.Disjoint ownedRest := fun x hx1 hx2 => by
    have h1 : ownedRest.lookup x = none := by
      simp [ownedRest, dropKeys_lookup, Finmap.mem_keys.mpr hx1]
    exact Option.some_ne_none _ ((Finmap.mem_iff.mp hx2).choose_spec.symm.trans h1)
  have heq : owned = pgU ∪ ownedRest := by
    apply Finmap.ext_lookup; intro x
    by_cases hx : x ∈ pgU
    · obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hx
      rw [Finmap.lookup_union_left hx, rd, hpgSub x row rd]
    · have hxk : x ∉ pgU.keys := fun m => hx (Finmap.mem_keys.mp m)
      rw [Finmap.lookup_union_right hx, dropKeys_lookup, ite_eq_right hxk]
  have hnot_lk : ∀ x, x ∉ pgU.keys → ownedRest.lookup x = owned.lookup x := fun x hx => by
    rw [dropKeys_lookup, ite_eq_right hx]
  refine ⟨heq, hdis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i row rd
    have hnot : i ∉ pgU.keys := fun hmP =>
      Finset.disjoint_left.mp hs.ticketsDisjStruct (Finmap.mem_of_lookup_eq_some rd) (hpgInStruct hmP)
    exact (hnot_lk i hnot).trans (hs.ticketsSub i row rd)
  · intro v hv
    have hnot3 : ∀ a ∈ ({addr v, loExt v, hiExt v} : Finset ℕ), a ∉ pgU.keys := by
      intro a ha hpgA
      by_cases hvu : v = u
      · subst hvu; exact Finset.disjoint_left.mp (hs.nodePageDisjHdr v hv) ha hpgA
      · exact Finset.disjoint_left.mp (hs.nodeOwnDisj v hv u hu hvu)
          (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hpgA)
    exact ⟨hnot_lk _ (hnot3 _ (by simp)), hnot_lk _ (hnot3 _ (by simp)), hnot_lk _ (hnot3 _ (by simp))⟩
  · intro v hv hvu i hi
    have hnot : i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp (hs.nodeOwnDisj v hv u hu hvu)
        (Finset.mem_union_right _ hi)
        (Finset.mem_union_right _ hpgI)
    exact hnot_lk i hnot
  · intro i hi
    have hnot : i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp hs.structDisjFleet (hpgInStruct hpgI) hi
    exact hnot_lk i hnot
  · intro k ref href
    have hnot : Registry.Native.loc c k ref ∉ pgU.keys := fun hpgI =>
      hs.nodeDisjReg u hu k ref href (Finset.mem_union_right _ hpgI)
    exact hnot_lk _ hnot
  · intro i hi
    have hnotL : loBnd i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) (Finset.mem_union_right _ hpgI) (by simp)
    have hnotH : hiBnd i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) (Finset.mem_union_right _ hpgI) (by simp)
    exact ⟨hnot_lk _ hnotL, hnot_lk _ hnotH⟩

/-- Helper: replacing a live node `u`'s routing page `(pgSlot u).rows` with a fresh/updated
disjoint page `pgNew` and updating only `{addr u, loExt u, hiExt u}` (preserving `addr u`'s
fields `1, 2, 10` and keeping fields `0..5` closed) preserves ALL 22 `StructInv` invariants! -/
theorem StructInv.replace_node {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned owned' resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    {u : ℕ} (hu : u ∈ liveNodes) (newSlot : PageSlot)
    (hpgOldSub : (pgSlot u).rows.keys ⊆ owned.keys)
    (hpgNewDisjRest : Disjoint newSlot.rows.keys (owned.keys \ (pgSlot u).rows.keys))
    (hkeys' : owned'.keys = newSlot.rows.keys ∪ (owned.keys \ (pgSlot u).rows.keys))
    (hout : ∀ x ∈ owned.keys \ (pgSlot u).rows.keys,
      x ≠ addr u → x ≠ loExt u → x ≠ hiExt u → owned'.lookup x = owned.lookup x)
    (hkeepR : ∀ rRow, owned.lookup (addr u) = some rRow →
      ∃ rRow', owned'.lookup (addr u) = some rRow' ∧
        rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 ∧ rRow' 10 = rRow 10)
    (hclosed' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header)) :
    let pgSlot' := Function.update pgSlot u newSlot
    StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes ∧
    nonFleet owned' resSet slot + (pgSlot u).rows.keys.card =
      nonFleet owned resSet slot + newSlot.rows.keys.card := by
  intro pgSlot'
  have hpgOldInStruct : (pgSlot u).rows.keys ⊆
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_right _ hx⟩))
  have hpgOldDisjFl : Disjoint (pgSlot u).rows.keys (fleetKeys resSet slot) :=
    hs.structDisjFleet.mono_left hpgOldInStruct
  have hflSubRest : fleetKeys resSet slot ⊆ owned.keys \ (pgSlot u).rows.keys := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hs.bkt.fleet.keys_sub hx, fun h => Finset.disjoint_left.mp hpgOldDisjFl h hx⟩
  have hpgNewDisjFl : Disjoint newSlot.rows.keys (fleetKeys resSet slot) :=
    hpgNewDisjRest.mono_right hflSubRest
  -- Key lookup preservation outside `{addr u, loExt u, hiExt u} ∪ pgOld`
  have h3InStruct : ({addr u, loExt u, hiExt u} : Finset ℕ) ⊆
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_left _ hx⟩))
  have h3InRest : ({addr u, loExt u, hiExt u} : Finset ℕ) ⊆ owned.keys \ (pgSlot u).rows.keys := by
    intro x hx
    have hxSt := h3InStruct hx
    have hxO : x ∈ owned.keys := by
      have : x ∈ owned.keys \ fleetKeys resSet slot := hs.ownedPartition.symm ▸ Finset.mem_union_right _ hxSt
      exact (Finset.mem_sdiff.mp this).1
    exact Finset.mem_sdiff.mpr ⟨hxO, fun h => Finset.disjoint_left.mp (hs.nodePageDisjHdr u hu) hx h⟩
  have hkeepOutside : ∀ x ∈ owned.keys \ (pgSlot u).rows.keys,
      x ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) → owned'.lookup x = owned.lookup x := by
    intro x hx h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
    exact hout x hx h3.1 h3.2.1 h3.2.2
  -- 1. `BucketRep S` via `BucketRep.replace_nonFleet`
  have hkeepReg : ∀ k ref, ref ∈ c.nodes.live →
      owned'.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref) := by
    intro k ref href
    have hnotU := hs.nodeDisjReg u hu k ref href
    unfold nodeOwnKeys at hnotU
    simp only [Finset.mem_union, not_or] at hnotU
    exact hkeepOutside _ (Finset.mem_sdiff.mpr ⟨hs.bkt.regIn k ref href, hnotU.2⟩) hnotU.1
  have hkeepFl : ∀ i ∈ fleetKeys resSet slot, owned'.lookup i = owned.lookup i := by
    intro i hi
    have hnot3 : i ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) := fun h =>
      Finset.disjoint_left.mp hs.structDisjFleet (h3InStruct h) hi
    exact hkeepOutside i (hflSubRest hi) hnot3
  have hkeepRes : ∀ r ∈ resSet, ∀ rRow, owned.lookup r = some rRow →
      ∃ rRow', owned'.lookup r = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 := by
    intro r hr rRow rd
    by_cases hru : r = addr u
    · subst hru
      obtain ⟨rRow', rd', h1, h2, _⟩ := hkeepR rRow rd
      exact ⟨rRow', rd', h1, h2⟩
    · rw [hs.resEq] at hr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      have hvL := List.mem_toFinset.mp hv
      have hvu : v ≠ u := fun eq => hru (congrArg addr eq)
      have hnotOwnU : addr v ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
        Finset.disjoint_left.mp (hs.nodeOwnDisj v hvL u hu hvu) (by simp [nodeOwnKeys]) hm
      unfold nodeOwnKeys at hnotOwnU
      simp only [Finset.mem_union, not_or] at hnotOwnU
      exact ⟨rRow, (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, hnotOwnU.2⟩) hnotOwnU.1).trans rd,
        rfl, rfl⟩
  have hbkt' := BucketRep.replace_nonFleet hs.bkt hkeepReg hkeepFl hkeepRes hclosed'
  -- Helper: keys of `navStructKeys` under `pgSlot'`
  have hpartNoFl : owned'.keys \ fleetKeys resSet slot =
      newSlot.rows.keys ∪ ((owned.keys \ fleetKeys resSet slot) \ (pgSlot u).rows.keys) := by
    ext x; simp only [hkeys', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hNew | ⟨hO, hNO⟩, hNF⟩
      · exact .inl hNew
      · exact .inr ⟨⟨hO, hNF⟩, hNO⟩
    · rintro (hNew | ⟨⟨hO, hNF⟩, hNO⟩)
      · exact ⟨.inl hNew, fun hF => Finset.disjoint_left.mp hpgNewDisjFl hNew hF⟩
      · exact ⟨.inr ⟨hO, hNO⟩, hNF⟩
  have hpgOldDisjOther : ∀ x,
      x ∈ tickets.keys ∪
        ((liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
          {addr u, loExt u, hiExt u} ∪
          lineSet.biUnion (fun i => {loBnd i, hiBnd i}) ∪
          c.nodes.live.biUnion (fun ref =>
            {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref})) →
      x ∉ (pgSlot u).rows.keys := by
    intro x hx hpg
    rcases Finset.mem_union.mp hx with hTk | hRest
    · exact Finset.disjoint_left.mp hs.ticketsDisjStruct hTk (hpgOldInStruct hpg)
    · rcases Finset.mem_union.mp hRest with hRest2 | hReg
      · rcases Finset.mem_union.mp hRest2 with hNodes | hBnd
        · rcases Finset.mem_union.mp hNodes with hOther | h3
          · obtain ⟨v, hv, hvOwn⟩ := Finset.mem_biUnion.mp hOther
            obtain ⟨hvu, hvM⟩ := Finset.mem_erase.mp hv
            exact Finset.disjoint_left.mp (hs.nodeOwnDisj v (List.mem_toFinset.mp hvM) u hu hvu)
              hvOwn (Finset.mem_union_right _ hpg)
          · exact Finset.disjoint_left.mp (hs.nodePageDisjHdr u hu) h3 hpg
        · obtain ⟨i, hi, hiB⟩ := Finset.mem_biUnion.mp hBnd
          exact Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) (Finset.mem_union_right _ hpg) hiB
      · obtain ⟨ref, href, hloc⟩ := Finset.mem_biUnion.mp hReg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hloc
        rcases hloc with rfl | rfl | rfl | rfl
        · exact hs.nodeDisjReg u hu none ref href (Finset.mem_union_right _ hpg)
        · exact hs.nodeDisjReg u hu (some .actual) ref href (Finset.mem_union_right _ hpg)
        · exact hs.nodeDisjReg u hu (some .canonical) ref href (Finset.mem_union_right _ hpg)
        · exact hs.nodeDisjReg u hu (some .settled) ref href (Finset.mem_union_right _ hpg)
  have hstructDecomp : ∀ (ps : ℕ → PageSlot),
      (∀ v ≠ u, ps v = pgSlot v) →
      navStructKeys c addr loExt hiExt loBnd hiBnd ps liveNodes lineSet =
        (ps u).rows.keys ∪
        ((liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
          {addr u, loExt u, hiExt u} ∪
          lineSet.biUnion (fun i => {loBnd i, hiBnd i}) ∪
          c.nodes.live.biUnion (fun ref =>
            {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref})) := by
    intro ps hps
    have hbi : liveNodes.toFinset.biUnion (nodeOwnKeys addr loExt hiExt ps) =
        nodeOwnKeys addr loExt hiExt ps u ∪
        (liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) := by
      have huIn : u ∈ liveNodes.toFinset := List.mem_toFinset.mpr hu
      rw [← Finset.insert_erase huIn, Finset.biUnion_insert]
      congr 1; refine Finset.biUnion_congr ?_ fun v hv => ?_
      · exact (Finset.erase_insert (Finset.notMem_erase u _)).symm
      · have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        simp [nodeOwnKeys, hps v hvu]
    unfold navStructKeys
    rw [hbi]; unfold nodeOwnKeys
    ext x; simp only [Finset.mem_union]
    constructor
    · rintro ((((h3 | hPg) | hOth) | hBnd) | hReg)
      · exact .inr (.inl (.inl (.inr h3)))
      · exact .inl hPg
      · exact .inr (.inl (.inl (.inl hOth)))
      · exact .inr (.inl (.inr hBnd))
      · exact .inr (.inr hReg)
    · rintro (hPg | (((hOth | h3) | hBnd) | hReg))
      · exact .inl (.inl (.inl (.inr hPg)))
      · exact .inl (.inl (.inr hOth))
      · exact .inl (.inl (.inl (.inl h3)))
      · exact .inl (.inr hBnd)
      · exact .inr hReg
  have hpart' : owned'.keys \ fleetKeys resSet slot =
      tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot' liveNodes lineSet := by
    rw [hpartNoFl, hs.ownedPartition,
      hstructDecomp pgSlot (fun _ _ => rfl),
      hstructDecomp pgSlot' (fun v hv => Function.update_of_ne hv ..)]
    simp only [pgSlot', Function.update_self]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hNew | ⟨hTk | (hOld | hOth), hNotOld⟩)
      · exact .inr (.inl hNew)
      · exact .inl hTk
      · exact (hNotOld hOld).elim
      · exact .inr (.inr hOth)
    · rintro (hTk | (hNew | hOth))
      · exact .inr ⟨.inl hTk, hpgOldDisjOther x (Finset.mem_union_left _ hTk)⟩
      · exact .inl hNew
      · exact .inr ⟨.inr (.inr hOth), hpgOldDisjOther x (Finset.mem_union_right _ (by simpa only [Finset.mem_union] using hOth))⟩
  have hpgNewNotOth : ∀ x,
      x ∈ tickets.keys ∪
        ((liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
          {addr u, loExt u, hiExt u} ∪
          lineSet.biUnion (fun i => {loBnd i, hiBnd i}) ∪
          c.nodes.live.biUnion (fun ref =>
            {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref})) →
      x ∉ newSlot.rows.keys := by
    intro x hx hNew
    have hxO : x ∈ owned.keys := by
      have : x ∈ owned.keys \ fleetKeys resSet slot := by
        rw [hs.ownedPartition, hstructDecomp pgSlot (fun _ _ => rfl)]
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      exact (Finset.mem_sdiff.mp this).1
    exact Finset.disjoint_left.mp hpgNewDisjRest hNew (Finset.mem_sdiff.mpr ⟨hxO, hpgOldDisjOther x hx⟩)
  -- Non-fleet cardinality equation
  have hnfEq : nonFleet owned' resSet slot + (pgSlot u).rows.keys.card =
      nonFleet owned resSet slot + newSlot.rows.keys.card := by
    unfold nonFleet
    rw [hpartNoFl, Finset.card_union_of_disjoint (hpgNewDisjRest.mono_right (fun x hx => by
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, h2⟩))]
    have hsub : (pgSlot u).rows.keys ⊆ owned.keys \ fleetKeys resSet slot := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hpgOldSub hx, fun hF => Finset.disjoint_left.mp hpgOldDisjFl hx hF⟩
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    omega
  refine ⟨⟨hbkt', hs.resEq, hs.liveHeads, hs.liveLines, ?_, hs.ticketsDisjFleet, ?_, ?_, hpart',
      ?_, ?_, ?_, hs.bndDisj, hs.bndDistinct, ?_, hs.bndDisjReg, ?_,
      hs.nodeOrderPerm, ?_, hs.nodeArHead, hs.lineOrderPerm, ?_, hs.lineArHead, hs.freshEmpty⟩, hnfEq⟩
  · intro i row rd
    have hiTk : i ∈ tickets.keys := Finmap.mem_of_lookup_eq_some rd
    have hiNotU : i ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) := fun h =>
      Finset.disjoint_left.mp hs.ticketsDisjStruct hiTk (h3InStruct h)
    have hiNotPg : i ∉ (pgSlot u).rows.keys := hpgOldDisjOther i (Finset.mem_union_left _ hiTk)
    exact (hkeepOutside i (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some (hs.ticketsSub i row rd), hiNotPg⟩) hiNotU).trans
      (hs.ticketsSub i row rd)
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hstructDecomp pgSlot' (fun v hv => Function.update_of_ne hv ..)] at hx2
    simp only [pgSlot', Function.update_self] at hx2
    rcases Finset.mem_union.mp hx2 with hNew | hOth
    · exact hpgNewNotOth x (Finset.mem_union_left _ hx1) hNew
    · have : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := by
        rw [hstructDecomp pgSlot (fun _ _ => rfl)]; exact Finset.mem_union_right _ hOth
      exact Finset.disjoint_left.mp hs.ticketsDisjStruct hx1 this
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have : x ∈ owned'.keys \ fleetKeys resSet slot := hpart'.symm ▸ Finset.mem_union_right _ hx1
    exact (Finset.mem_sdiff.mp this).2 hx2
  · intro v1 hv1 v2 hv2 hne
    by_cases h1 : v1 = u
    · subst h1
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx2' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot v2 := by
        simpa [nodeOwnKeys, pgSlot', Function.update_of_ne hne.symm] using hx2
      simp only [nodeOwnKeys, pgSlot', Function.update_self, Finset.mem_union] at hx1
      rcases hx1 with h3 | hNew
      · exact Finset.disjoint_left.mp (hs.nodeOwnDisj v1 hv1 v2 hv2 hne) (Finset.mem_union_left _ h3) hx2'
      · exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v2, Finset.mem_erase.mpr ⟨hne.symm, List.mem_toFinset.mpr hv2⟩,
            hx2'⟩))))) hNew
    · by_cases h2 : v2 = u
      · subst h2
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hx1' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot v1 := by
          simpa [nodeOwnKeys, pgSlot', Function.update_of_ne h1] using hx1
        simp only [nodeOwnKeys, pgSlot', Function.update_self, Finset.mem_union] at hx2
        rcases hx2 with h3 | hNew
        · exact Finset.disjoint_left.mp (hs.nodeOwnDisj v1 hv1 v2 hv2 hne) hx1' (Finset.mem_union_left _ h3)
        · exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v1, Finset.mem_erase.mpr ⟨h1, List.mem_toFinset.mpr hv1⟩,
              hx1'⟩))))) hNew
      · simp only [nodeOwnKeys, pgSlot', Function.update_of_ne h1, Function.update_of_ne h2]
        exact hs.nodeOwnDisj v1 hv1 v2 hv2 hne
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; simp only [pgSlot', Function.update_self]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hx1)))) hx2
    · simp only [pgSlot', Function.update_of_ne hvu]; exact hs.nodePageDisjHdr v hv
  · intro v hv i hi
    by_cases hvu : v = u
    · subst hvu; simp only [nodeOwnKeys, pgSlot', Function.update_self]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with h3 | hNew
      · exact Finset.disjoint_left.mp (hs.nodeDisjBnd v hv i hi) (Finset.mem_union_left _ h3) hx2
      · exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi, hx2⟩)))) hNew
    · simp only [nodeOwnKeys, pgSlot', Function.update_of_ne hvu]; exact hs.nodeDisjBnd v hv i hi
  · intro v hv k ref href
    by_cases hvu : v = u
    · subst hvu; simp only [nodeOwnKeys, pgSlot', Function.update_self, Finset.mem_union, not_or]
      refine ⟨fun h3 => hs.nodeDisjReg v hv k ref href (Finset.mem_union_left _ h3), fun hNew => ?_⟩
      exact hpgNewNotOth (Registry.Native.loc c k ref)
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ref, href, by
          cases k with
          | none => simp [Registry.Native.loc]
          | some l => cases l <;> simp [Registry.Native.loc]⟩)))
        hNew
    · simp only [nodeOwnKeys, pgSlot', Function.update_of_ne hvu]; exact hs.nodeDisjReg v hv k ref href
  · intro i hi
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hs.lineBounds i hi
    have hnotU_lo : loBnd i ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) hm (by simp)
    have hnotU_hi : hiBnd i ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) hm (by simp)
    unfold nodeOwnKeys at hnotU_lo hnotU_hi
    simp only [Finset.mem_union, not_or] at hnotU_lo hnotU_hi
    have hloOwn : loBnd i ∈ owned.keys := by obtain ⟨r, rd, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd
    have hhiOwn : hiBnd i ∈ owned.keys := by obtain ⟨r, rd, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd
    have htkMem : tkAddr i ∈ tickets.keys := by obtain ⟨r, rd, _⟩ := hpt; exact Finmap.mem_of_lookup_eq_some rd
    have htkNot3 : tkAddr i ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) := fun h =>
      Finset.disjoint_left.mp hs.ticketsDisjStruct htkMem (h3InStruct h)
    have htkNotPg : tkAddr i ∉ (pgSlot u).rows.keys := hpgOldDisjOther _ (Finset.mem_union_left _ htkMem)
    exact ⟨⟨lRow, (hkeepReg none (.line i) ((hs.liveLines i).mpr hi)).trans lRd, l6, l7⟩,
      hloB.mono (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨hloOwn, hnotU_lo.2⟩) hnotU_lo.1),
      hhiB.mono (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨hhiOwn, hnotU_hi.2⟩) hnotU_hi.1),
      hpt, ⟨tkRow, (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some tkRd, htkNotPg⟩) htkNot3).trans tkRd, tk6⟩⟩
  · have hsp : ∀ xs : List ℕ,
        (∀ x ∈ xs, ∀ r, owned.lookup x = some r → ∃ r', owned'.lookup x = some r' ∧ r' 10 = r 10) →
        Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r, rd, hnext⟩, tail⟩
        obtain ⟨r', rd', e10⟩ := h10 x List.mem_cons_self r rd
        exact ⟨⟨r', rd', e10.trans hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx r rd => ?_) hs.nodeSpine
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hvL := List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hv)
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨r', rd', _, _, e10⟩ := hkeepR r rd
      exact ⟨r', rd', e10⟩
    · have hnotOwnU : addr v ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
        Finset.disjoint_left.mp (hs.nodeOwnDisj v hvL u hu hvu) (by simp [nodeOwnKeys]) hm
      unfold nodeOwnKeys at hnotOwnU; simp only [Finset.mem_union, not_or] at hnotOwnU
      exact ⟨r, (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, hnotOwnU.2⟩) hnotOwnU.1).trans rd, rfl⟩
  · have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = owned.lookup x) →
        Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r, rd, hnext⟩, tail⟩
        exact ⟨⟨r, (h10 x List.mem_cons_self).trans rd, hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hs.lineSpine
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiL := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
    exact hkeepReg none (.line i) ((hs.liveLines i).mpr hiL)

/-- Universal node-addition lemma: given `StructInv` on `ownedOld`, an optional pre-absorbed
disjoint page `pgNew` (`ownedMid = pgNew ∪ ownedOld`), and the output of `allocDirNode_runs`
for a fresh node `uNew ∉ liveNodes`, re-establishes ALL 22 `StructInv` invariants on
`uNew :: liveNodes` and `uNew :: nodeOrder`!
Serves `putEmpty`, `putLeaf`, `putAscendTwo` (split), AND `putRootFinish` (root split)! -/
theorem StructInv.add_node {S : PhysSecondary hp X}
    {c c' : Registry.Native.Directory} {e : Registry.Native.Extra}
    {addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ}
    {pgSlot : ℕ → PageSlot} {point : ℕ → Point} {tag : Point → ℕ}
    {tickets ownedOld pgNew ownedR regRows owned' : Rows 12}
    {resSet lineSet : Finset ℕ} {slot : ℕ → Slot S}
    {nodeArW lineArW : Word} {nodeOrder lineOrder : List ℕ}
    {db : BucketMemory.State V} {bounds : RecordKeys.Bounds} {liveNodes : List ℕ}
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets ownedOld
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    {uNew r loE hiE aHdr : ℕ} (newPgSlot : PageSlot)
    (hpgRowsEq : newPgSlot.rows = pgNew)
    (huFresh : uNew ∉ liveNodes)
    (hpgDisOld : pgNew.Disjoint ownedOld)
    (hrNotMid : r ∉ (pgNew ∪ ownedOld).keys)
    (hloNotMid : loE ∉ (pgNew ∪ ownedOld).keys)
    (hhiNotMid : hiE ∉ (pgNew ∪ ownedOld).keys)
    (hrNeLo : r ≠ loE) (hrNeHi : r ≠ hiE) (hloNeHi : loE ≠ hiE)
    (hownRKeys : ownedR.keys = {aHdr}) (hownRDisMid : ownedR.Disjoint (pgNew ∪ ownedOld))
    (haNeR : aHdr ≠ r) (haNeLo : aHdr ≠ loE) (haNeHi : aHdr ≠ hiE)
    (hregDisMid : regRows.Disjoint (pgNew ∪ ownedOld)) (hregDisOwnR : regRows.Disjoint ownedR)
    (hrNotReg : r ∉ regRows.keys) (hloNotReg : loE ∉ regRows.keys) (hhiNotReg : hiE ∉ regRows.keys)
    (hc'Live : c'.nodes.live = insert (.head uNew) c.nodes.live)
    (hc'Stable : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c' k ref = Registry.Native.loc c k ref)
    (hregCells : regRows.keys = ({c'.nodes.address (.head uNew), c'.link .actual (.head uNew),
      c'.link .canonical (.head uNew), c'.link .settled (.head uNew)} : Finset ℕ))
    (hown'Keys : owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ (pgNew ∪ ownedOld).keys)))))
    (hown'Old : ∀ j ∈ (pgNew ∪ ownedOld).keys, owned'.lookup j = (pgNew ∪ ownedOld).lookup j)
    (hr10 : ∃ rRow, owned'.lookup r = some rRow ∧ rRow 10 = nodeArW)
    (hbkt' : BucketRep S c' (Registry.Native.moreExtra e (.head uNew)) (Function.update addr uNew r) point
      owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) db) :
    StructInv S c' (Registry.Native.moreExtra e (.head uNew))
      (Function.update addr uNew r) (Function.update loExt uNew loE) (Function.update hiExt uNew hiE)
      loBnd hiBnd tkAddr (Function.update pgSlot uNew newPgSlot) point tag tickets owned'
      (insert r resSet) lineSet (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (.ptr r) lineArW (uNew :: nodeOrder) lineOrder db bounds (uNew :: liveNodes) := by
  let addr' := Function.update addr uNew r
  let loExt' := Function.update loExt uNew loE
  let hiExt' := Function.update hiExt uNew hiE
  let pgSlot' := Function.update pgSlot uNew newPgSlot
  let slot' := Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩
  have hmidKeys : (pgNew ∪ ownedOld).keys = pgNew.keys ∪ ownedOld.keys := Finmap.keys_union ..
  have hrNotOld : r ∉ ownedOld.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hloNotOld : loE ∉ ownedOld.keys := fun hm => hloNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hhiNotOld : hiE ∉ ownedOld.keys := fun hm => hhiNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hrNotPg : r ∉ pgNew.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hloNotPg : loE ∉ pgNew.keys := fun hm => hloNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hhiNotPg : hiE ∉ pgNew.keys := fun hm => hhiNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hownRDisOld : ownedR.Disjoint ownedOld := fun x h1 h2 => hownRDisMid x h1 (Finmap.mem_union.mpr (.inr h2))
  have hownRDisPg : ownedR.Disjoint pgNew := fun x h1 h2 => hownRDisMid x h1 (Finmap.mem_union.mpr (.inl h2))
  have hregDisOld : regRows.Disjoint ownedOld := fun x h1 h2 => hregDisMid x h1 (Finmap.mem_union.mpr (.inr h2))
  have hregDisPg : regRows.Disjoint pgNew := fun x h1 h2 => hregDisMid x h1 (Finmap.mem_union.mpr (.inl h2))
  have hrNotRes : r ∉ resSet := fun hm => by
    obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (hs.bkt.fleet.slots r hm)
    exact hrNotOld (Finmap.mem_of_lookup_eq_some sRd)
  have hflKeys' : fleetKeys (insert r resSet) slot' = ownedR.keys ∪ fleetKeys resSet slot := by
    unfold fleetKeys; rw [Finset.biUnion_insert]; simp only [slot', Function.update_self]
    congr 1; refine Finset.biUnion_congr rfl fun s0 hs0 => ?_
    have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
    simp [Function.update_of_ne hne]
  have hlookupOld : ∀ j ∈ ownedOld.keys, owned'.lookup j = ownedOld.lookup j := fun j hj =>
    (hown'Old j (hmidKeys ▸ Finset.mem_union_right _ hj)).trans
      (Finmap.lookup_union_right (fun hm => hpgDisOld j hm (Finmap.mem_keys.mp hj)))
  have hresEq' : insert r resSet = (uNew :: liveNodes).toFinset.image addr' := by
    rw [List.toFinset_cons, Finset.image_insert]; simp only [addr', Function.update_self]
    rw [hs.resEq]; congr 1
    refine Finset.image_congr fun v hv => ?_
    have hne : v ≠ uNew := fun eq => huFresh (eq ▸ List.mem_toFinset.mp hv)
    simp [Function.update_of_ne hne]
  have hliveHeads' : ∀ u, Incidence.Ref.head u ∈ c'.nodes.live ↔ u ∈ uNew :: liveNodes := fun u => by
    rw [hc'Live, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (h | h)
      · cases h; exact .inl rfl
      · exact .inr ((hs.liveHeads u).mp h)
    · rintro (rfl | h)
      · exact .inl rfl
      · exact .inr ((hs.liveHeads u).mpr h)
  have hliveLines' : ∀ i, Incidence.Ref.line i ∈ c'.nodes.live ↔ i ∈ lineSet := fun i => by
    rw [hc'Live, Finset.mem_insert]
    exact ⟨fun h => (hs.liveLines i).mp (h.resolve_left (by simp)), fun h => .inr ((hs.liveLines i).mpr h)⟩
  -- Express `navStructKeys` under updated maps
  have hstructNew :
      navStructKeys c' addr' loExt' hiExt' loBnd hiBnd pgSlot' (uNew :: liveNodes) lineSet =
      insert r (insert loE (insert hiE (pgNew.keys ∪ (regRows.keys ∪
        navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet)))) := by
    have hbiNodes : (uNew :: liveNodes).toFinset.biUnion (nodeOwnKeys addr' loExt' hiExt' pgSlot') =
        ({r, loE, hiE} ∪ pgNew.keys) ∪ liveNodes.toFinset.biUnion (nodeOwnKeys addr loExt hiExt pgSlot) := by
      rw [List.toFinset_cons, Finset.biUnion_insert]
      congr 1
      · simp [nodeOwnKeys, addr', loExt', hiExt', pgSlot', hpgRowsEq]
      · refine Finset.biUnion_congr rfl fun v hv => ?_
        have hne : v ≠ uNew := fun eq => huFresh (eq ▸ List.mem_toFinset.mp hv)
        simp [nodeOwnKeys, addr', loExt', hiExt', pgSlot', Function.update_of_ne hne]
    have hbiReg : c'.nodes.live.biUnion (fun ref =>
        ({c'.nodes.address ref, c'.link .actual ref, c'.link .canonical ref, c'.link .settled ref} : Finset ℕ)) =
        regRows.keys ∪ c.nodes.live.biUnion (fun ref =>
        ({c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref} : Finset ℕ)) := by
      rw [hc'Live, Finset.biUnion_insert, hregCells]
      congr 1; refine Finset.biUnion_congr rfl fun ref href => ?_
      have h0 := hc'Stable none ref href
      have h1 := hc'Stable (some .actual) ref href
      have h2 := hc'Stable (some .canonical) ref href
      have h3 := hc'Stable (some .settled) ref href
      change c'.nodes.address ref = c.nodes.address ref at h0
      change c'.link .actual ref = c.link .actual ref at h1
      change c'.link .canonical ref = c.link .canonical ref at h2
      change c'.link .settled ref = c.link .settled ref at h3
      rw [h0, h1, h2, h3]
    unfold navStructKeys
    rw [hbiNodes, hbiReg]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((((rfl | rfl | rfl) | hPg) | hN) | hB) | (hReg | hRO))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl hPg)))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl hN))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr hB))))))
      · exact .inr (.inr (.inr (.inr (.inl hReg))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hRO)))))
    · rintro (rfl | rfl | rfl | hPg | hReg | ((hN | hB) | hRO))
      · exact .inl (.inl (.inl (.inl (.inl rfl))))
      · exact .inl (.inl (.inl (.inl (.inr (.inl rfl)))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr rfl)))))
      · exact .inl (.inl (.inl (.inr hPg)))
      · exact .inr (.inl hReg)
      · exact .inl (.inl (.inr hN))
      · exact .inl (.inr hB)
      · exact .inr (.inr hRO)
  -- Helper: every old struct/ticket key is in `ownedOld.keys`
  have holdStructSub : navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet ⊆ ownedOld.keys := fun x hx =>
    (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_right _ hx)).1
  have holdTkSub : tickets.keys ⊆ ownedOld.keys := fun x hx =>
    (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_left _ hx)).1
  -- Disjointness helpers for the new cells vs `fleetKeys'`
  have hnewDisjFl' : ∀ x,
      x ∈ insert r (insert loE (insert hiE (pgNew.keys ∪ regRows.keys))) →
      x ∉ fleetKeys (insert r resSet) slot' := by
    intro x hx hfl
    rw [hflKeys', Finset.mem_union] at hfl
    simp only [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | rfl | rfl | hPg | hReg
    · exact hfl.elim (fun h => haNeR (Finset.mem_singleton.mp (hownRKeys ▸ h)).symm) (fun h => hrNotOld (hs.bkt.fleet.keys_sub h))
    · exact hfl.elim (fun h => haNeLo (Finset.mem_singleton.mp (hownRKeys ▸ h)).symm) (fun h => hloNotOld (hs.bkt.fleet.keys_sub h))
    · exact hfl.elim (fun h => haNeHi (Finset.mem_singleton.mp (hownRKeys ▸ h)).symm) (fun h => hhiNotOld (hs.bkt.fleet.keys_sub h))
    · exact hfl.elim (fun h => hownRDisPg x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp hPg))
        (fun h => hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp (hs.bkt.fleet.keys_sub h)))
    · exact hfl.elim (fun h => hregDisOwnR x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp h))
        (fun h => hregDisOld x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp (hs.bkt.fleet.keys_sub h)))
  have hpart' : owned'.keys \ fleetKeys (insert r resSet) slot' =
      tickets.keys ∪ navStructKeys c' addr' loExt' hiExt' loBnd hiBnd pgSlot' (uNew :: liveNodes) lineSet := by
    rw [hstructNew, hown'Keys, hmidKeys]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | rfl | rfl | hOR | hReg | hPg | hO, hNF⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact (hNF (hflKeys' ▸ Finset.mem_union_left _ hOR)).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inl hReg)))))
      · exact .inr (.inr (.inr (.inr (.inl hPg))))
      · have hNFold : x ∉ fleetKeys resSet slot := fun h => hNF (hflKeys' ▸ Finset.mem_union_right _ h)
        have hm := Finset.mem_union.mp (hs.ownedPartition ▸ Finset.mem_sdiff.mpr ⟨hO, hNFold⟩)
        rcases hm with hTk | hSt
        · exact .inl hTk
        · exact .inr (.inr (.inr (.inr (.inr (.inr hSt)))))
    · rintro (hTk | (rfl | rfl | rfl | hPg | hReg | hSt))
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (holdTkSub hTk)))))), fun hF => by
          rw [hflKeys', Finset.mem_union] at hF
          exact hF.elim (fun h => hownRDisOld x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp (holdTkSub hTk)))
            (fun h => Finset.disjoint_left.mp hs.ticketsDisjFleet hTk h)⟩
      · exact ⟨.inl rfl, hnewDisjFl' x (by simp)⟩
      · exact ⟨.inr (.inl rfl), hnewDisjFl' x (by simp)⟩
      · exact ⟨.inr (.inr (.inl rfl)), hnewDisjFl' x (by simp)⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hPg))))), hnewDisjFl' x (by simp [hPg])⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inl hReg)))), hnewDisjFl' x (by simp [hReg])⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (holdStructSub hSt)))))), fun hF => by
          rw [hflKeys', Finset.mem_union] at hF
          exact hF.elim (fun h => hownRDisOld x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp (holdStructSub hSt)))
            (fun h => Finset.disjoint_left.mp hs.structDisjFleet hSt h)⟩
  -- Build `StructInv`
  refine ⟨hbkt', hresEq', hliveHeads', hliveLines',
    fun i row rd => (hlookupOld i (Finmap.mem_of_lookup_eq_some (hs.ticketsSub i row rd))).trans (hs.ticketsSub i row rd),
    ?_, ?_, ?_, hpart', ?_, ?_, ?_, hs.bndDisj, hs.bndDistinct, ?_, ?_, ?_,
    ⟨List.nodup_cons.mpr ⟨fun hm => huFresh (List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hm)),
      hs.nodeOrderPerm.1⟩, by rw [List.toFinset_cons, List.toFinset_cons, hs.nodeOrderPerm.2]⟩,
    ?_, by simp [Arena.front], hs.lineOrderPerm, ?_, ?_,
    fun u hu => hs.freshEmpty u (fun hm => hu (List.mem_cons_of_mem _ hm))⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hflKeys', Finset.mem_union] at hx2
    exact hx2.elim (fun h => hownRDisOld x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp (holdTkSub hx1)))
      (fun h => Finset.disjoint_left.mp hs.ticketsDisjFleet hx1 h)
  · rw [hstructNew, Finset.disjoint_left]; intro x hx1 hx2
    have hxO := holdTkSub hx1
    simp only [Finset.mem_insert, Finset.mem_union] at hx2
    rcases hx2 with rfl | rfl | rfl | hPg | hReg | hSt
    · exact hrNotOld hxO
    · exact hloNotOld hxO
    · exact hhiNotOld hxO
    · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · exact hregDisOld x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp hxO)
    · exact Finset.disjoint_left.mp hs.ticketsDisjStruct hx1 hSt
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have := hpart'.symm ▸ Finset.mem_union_right _ hx1
    exact (Finset.mem_sdiff.mp this).2 hx2
  · intro u1 hu1 u2 hu2 hne
    rcases List.mem_cons.mp hu1 with rfl | h1 <;> rcases List.mem_cons.mp hu2 with rfl | h2
    · exact (hne rfl).elim
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      have h2ne : u2 ≠ u1 := hne.symm
      have hx2' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot u2 := by
        simpa [nodeOwnKeys, Function.update_of_ne h2ne] using hx2
      simp only [nodeOwnKeys, Function.update_self, hpgRowsEq, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx1
      have hxO : x ∈ ownedOld.keys := holdStructSub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u2, List.mem_toFinset.mpr h2, hx2'⟩)))
      rcases hx1 with (rfl | rfl | rfl) | hPg
      · exact hrNotOld hxO
      · exact hloNotOld hxO
      · exact hhiNotOld hxO
      · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx1' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot u1 := by
        simpa [nodeOwnKeys, Function.update_of_ne hne] using hx1
      simp only [nodeOwnKeys, Function.update_self, hpgRowsEq, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx2
      have hxO : x ∈ ownedOld.keys := holdStructSub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u1, List.mem_toFinset.mpr h1, hx1'⟩)))
      rcases hx2 with (rfl | rfl | rfl) | hPg
      · exact hrNotOld hxO
      · exact hloNotOld hxO
      · exact hhiNotOld hxO
      · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · have h1ne : u1 ≠ uNew := fun eq => huFresh (eq ▸ h1)
      have h2ne : u2 ≠ uNew := fun eq => huFresh (eq ▸ h2)
      simp only [nodeOwnKeys, Function.update_of_ne h1ne, Function.update_of_ne h2ne]
      exact hs.nodeOwnDisj u1 h1 u2 h2 hne
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hold
    · simp only [Function.update_self, hpgRowsEq]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl
      · exact hrNotPg hx2
      · exact hloNotPg hx2
      · exact hhiNotPg hx2
    · have hne : u ≠ uNew := fun eq => huFresh (eq ▸ hold)
      simp only [Function.update_of_ne hne]
      exact hs.nodePageDisjHdr u hold
  · intro u hu i hi
    rcases List.mem_cons.mp hu with rfl | hold
    · simp only [nodeOwnKeys, Function.update_self, hpgRowsEq]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxO : x ∈ ownedOld.keys := holdStructSub (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, hi, hx2⟩)))
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with (rfl | rfl | rfl) | hPg
      · exact hrNotOld hxO
      · exact hloNotOld hxO
      · exact hhiNotOld hxO
      · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · have hne : u ≠ uNew := fun eq => huFresh (eq ▸ hold)
      simp only [nodeOwnKeys, Function.update_of_ne hne]
      exact hs.nodeDisjBnd u hold i hi
  · intro u hu k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases List.mem_cons.mp hu with rfl | hold
    · simp only [nodeOwnKeys, Function.update_self, hpgRowsEq,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases href with rfl | hrefOld
      · have hlocReg : Registry.Native.loc c' k (.head u) ∈ regRows.keys := by
          rw [hregCells]; cases k with | none => simp [Registry.Native.loc] | some l => cases l <;> simp [Registry.Native.loc]
        exact ⟨⟨fun eq => hrNotReg (eq ▸ hlocReg), fun eq => hloNotReg (eq ▸ hlocReg),
          fun eq => hhiNotReg (eq ▸ hlocReg)⟩, fun hPg => hregDisPg _ (Finmap.mem_keys.mp hlocReg) (Finmap.mem_keys.mp hPg)⟩
      · rw [hc'Stable k ref hrefOld]
        have hlocO := hs.bkt.regIn k ref hrefOld
        exact ⟨⟨fun eq => hrNotOld (eq ▸ hlocO), fun eq => hloNotOld (eq ▸ hlocO),
          fun eq => hhiNotOld (eq ▸ hlocO)⟩, fun hPg => hpgDisOld _ (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hlocO)⟩
    · have hne : u ≠ uNew := fun eq => huFresh (eq ▸ hold)
      simp only [nodeOwnKeys, Function.update_of_ne hne]
      rcases href with rfl | hrefOld
      · have hlocReg : Registry.Native.loc c' k (.head uNew) ∈ regRows.keys := by
          rw [hregCells]; cases k with | none => simp [Registry.Native.loc] | some l => cases l <;> simp [Registry.Native.loc]
        intro hm
        have hxO : Registry.Native.loc c' k (.head uNew) ∈ ownedOld.keys := holdStructSub
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hold, hm⟩)))
        exact hregDisOld _ (Finmap.mem_keys.mp hlocReg) (Finmap.mem_keys.mp hxO)
      · rw [hc'Stable k ref hrefOld]; exact hs.nodeDisjReg u hold k ref hrefOld
  · intro i hi k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hrefOld
    · have hlocReg : Registry.Native.loc c' k (.head uNew) ∈ regRows.keys := by
        rw [hregCells]; cases k with | none => simp [Registry.Native.loc] | some l => cases l <;> simp [Registry.Native.loc]
      intro hm
      have hxO : Registry.Native.loc c' k (.head uNew) ∈ ownedOld.keys := holdStructSub
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)))
      exact hregDisOld _ (Finmap.mem_keys.mp hlocReg) (Finmap.mem_keys.mp hxO)
    · rw [hc'Stable k ref hrefOld]; exact hs.bndDisjReg i hi k ref hrefOld
  · intro i hi
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hs.lineBounds i hi
    have hiLive : Incidence.Ref.line i ∈ c.nodes.live := (hs.liveLines i).mpr hi
    have hlocEq : c'.nodes.address (.line i) = c.nodes.address (.line i) := hc'Stable none (.line i) hiLive
    have hloO : loBnd i ∈ ownedOld.keys := by obtain ⟨r0, rd0, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd0
    have hhiO : hiBnd i ∈ ownedOld.keys := by obtain ⟨r0, rd0, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd0
    exact ⟨⟨lRow, by rw [hlocEq]; exact (hlookupOld _ (Finmap.mem_of_lookup_eq_some lRd)).trans lRd, l6, l7⟩,
      hloB.mono (hlookupOld _ hloO), hhiB.mono (hlookupOld _ hhiO), hpt,
      ⟨tkRow, (hlookupOld _ (Finmap.mem_of_lookup_eq_some tkRd)).trans tkRd, hlocEq.symm ▸ tk6⟩⟩
  · have hmapTail : nodeOrder.map addr' = nodeOrder.map addr := List.map_congr_left fun v hv => by
      have hne : v ≠ uNew := fun eq => huFresh (List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr (eq ▸ hv)))
      simp [addr', Function.update_of_ne hne]
    simp only [List.map_cons, Function.update_self]
    rw [hmapTail]
    obtain ⟨rRow, rdR, hr10'⟩ := hr10
    refine ⟨⟨rRow, rdR, hr10'.trans hs.nodeArHead⟩, ?_⟩
    have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = ownedOld.lookup x) →
        Arena.SpineAt (F := 10) 10 ownedOld xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r0, rd0, hnext⟩, tail⟩
        exact ⟨⟨r0, (h10 x List.mem_cons_self).trans rd0, hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hs.nodeSpine
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hvL := List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hv)
    exact hlookupOld _ (holdStructSub (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvL, by simp [nodeOwnKeys]⟩))))
  · have hmapLine : lineOrder.map (fun i => c'.nodes.address (.line i)) =
        lineOrder.map (fun i => c.nodes.address (.line i)) := List.map_congr_left fun i hi => by
      have hiL : i ∈ lineSet := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
      exact hc'Stable none (.line i) ((hs.liveLines i).mpr hiL)
    rw [hmapLine]
    have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = ownedOld.lookup x) →
        Arena.SpineAt (F := 10) 10 ownedOld xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r0, rd0, hnext⟩, tail⟩
        exact ⟨⟨r0, (h10 x List.mem_cons_self).trans rd0, hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hs.lineSpine
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiL : i ∈ lineSet := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
    exact hlookupOld _ (hs.bkt.regIn none (.line i) ((hs.liveLines i).mpr hiL))
  · have hmapLine : lineOrder.map (fun i => c'.nodes.address (.line i)) =
        lineOrder.map (fun i => c.nodes.address (.line i)) := List.map_congr_left fun i hi => by
      have hiL : i ∈ lineSet := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
      exact hc'Stable none (.line i) ((hs.liveLines i).mpr hiL)
    rw [hmapLine]; exact hs.lineArHead

/-- Unified physical invariant during bottom-up `putAscend` at height `h`, embedding `StructInv`. -/
structure MidNavRep (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (point : ℕ → Point) (tag : Point → ℕ)
    (tickets owned : Rows 12) (resSet lineSet : Finset ℕ) (slot : ℕ → Slot S)
    (nodeArW lineArW : Word) (nodeOrder lineOrder : List ℕ)
    (db : BucketMemory.State V) (bounds : RecordKeys.Bounds)
    (liveNodes : List ℕ) (rootPar : ℕ)
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    (up : AscentPath h cur hRoot tRoot)
    (b : RecordKeys.Batch h) (extents : ℕ → RecordKeys.Site) : Prop where
  inv : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
    resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes
  growthOk : GrowthTreeOk c addr loExt hiExt pgSlot tag tickets owned extents h b.result
  ancOk : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up
  liveNd : liveNodes.Nodup
  liveEq : liveNodes.toFinset = up.outsideNodes.toFinset ∪ (growthNodes h b.result).toFinset
  liveDisj : Disjoint up.outsideNodes.toFinset (growthNodes h b.result).toFinset
  growthNd : (growthNodes h b.result).Nodup
  outsideNd : up.outsideNodes.Nodup
  liveFresh : ∀ u ∈ liveNodes, u < b.fresh ∧ u ≠ rootPar
  rootParLt : rootPar < b.fresh

/-- Helper: `∑ u ∈ up.outsideNodes.toFinset, (pgSlot u).rows.keys.card ≤ nonFleet`. -/
theorem MidNavRep.sum_outside_pages_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar h hRoot cur tRoot up b extents}
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (h := h) (hRoot := hRoot) (cur := cur) (tRoot := tRoot) up b extents) :
    (∑ u ∈ up.outsideNodes.toFinset, (pgSlot u).rows.keys.card) ≤ nonFleet owned resSet slot := by
  have hsub : up.outsideNodes.toFinset ⊆ liveNodes.toFinset := by
    rw [hm.liveEq]; exact Finset.subset_union_left
  have hdis : Set.PairwiseDisjoint (↑up.outsideNodes.toFinset : Set ℕ) (fun u => (pgSlot u).rows.keys) := by
    intro u hu v hv hne
    have huL := List.mem_toFinset.mp (hsub hu)
    have hvL := List.mem_toFinset.mp (hsub hv)
    exact (hm.inv.nodeOwnDisj u huL v hvL hne).mono Finset.subset_union_right Finset.subset_union_right
  rw [← Finset.card_biUnion hdis, nonFleet, hm.inv.ownedPartition]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨u, hu, hxU⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨u, hsub hu, Finset.mem_union_right _ hxU⟩)))

/-- One descent step splits `TreeAt12` at `(h + 1, (u, st))` into `AscentNodesOk` on
`.step u st focus ... up` + `TreeAt12` on the focused child `(h, focus.entry.data)`. -/
theorem treeAt12_step_descend {c addr loExt hiExt pgSlot tag tickets owned extents}
    {h hRoot : ℕ} {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {tRoot : RecordKeys.Tree hRoot}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents (h + 1) (u, st))
    (hlnk : treePageLinked (h + 1) (u, st))
    (hval : treeValidKeys tag (h + 1) (u, st))
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up)
    (focus : RecordKeys.Page.Focus (RecordKeys.Tree h))
    (hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir) :
    AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents
      (.step u st focus rfl hclose up) ∧
    treePageLinked h focus.entry.data ∧
    treeValidKeys tag h focus.entry.data ∧
    TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h focus.entry.data := by
  obtain ⟨hn, har, hext, hpgAt, hpgSub, hch⟩ := ht
  have hperm := pageItems_close_perm focus.path (.tip focus.entry)
  rw [hclose] at hperm
  have hfMem : focus.entry ∈ pageItems st.dir :=
    hperm.mem_iff.mpr (List.mem_append_right _ (by simp [pageItems]))
  have hsibMem : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ch ∈ pageItems st.dir := fun f hf ch hch =>
    hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, hch⟩))
  refine ⟨⟨hn, har, hext, hlnk.1, hval.1, hpgAt, hpgSub, fun f hf ch hchF => ?_, hanc⟩,
    hlnk.2 focus.entry hfMem, hval.2 focus.entry hfMem, (hch focus.entry hfMem).2.2⟩
  have hcm := hsibMem f hf ch hchF
  obtain ⟨h1, h2, h3⟩ := hch ch hcm
  exact ⟨h1, h2, hlnk.2 ch hcm, hval.2 ch hcm, h3⟩

/-- Every `PageAt12` row satisfies the 6-field non-fleet pointer closure needed for
`BucketRep.absorb_nonFleet` whenever every child address lies in `owned.keys \ fleetKeys`. -/
theorem pageAt12_closed6 {α : Type*} {childAddr : α → ℕ} {tickets pg owned : Rows 12}
    {flKeys : Finset ℕ} {p : RecordKeys.Page α} {root : ℕ} {arenaW : Word} {arenaList : List ℕ}
    (hp : PageAt12 childAddr tickets pg p root arenaW arenaList)
    (htk : tickets.keys ⊆ owned.keys \ flKeys)
    (hch : ∀ e ∈ pageItems p, childAddr e.data ∈ owned.keys \ flKeys)
    (hpgDisFl : Disjoint pg.keys flKeys) :
    ∀ j row, pg.lookup j = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ (pg ∪ owned).keys \ flKeys := by
  intro j row rd f a hf
  have hjIn : j ∈ arenaList.toFinset := hp.keys ▸ Finmap.mem_of_lookup_eq_some rd
  have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr a := by
    have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
    rwa [this]
  rcases hp.tree.closed09 j hjIn row rd (Fin.castAdd 4 f) a hf10 with hInPg | hInTk | ⟨e, he, rfl⟩
  · rw [hp.keys.symm] at hInPg
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hInPg,
      fun hF => Finset.disjoint_left.mp hpgDisFl hInPg hF⟩
  · have h := Finset.mem_sdiff.mp (htk hInTk)
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_right _ h.1, h.2⟩
  · have h := Finset.mem_sdiff.mp (hch e he)
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_right _ h.1, h.2⟩

/-- Page isolation invariant: no non-fleet row outside `(pgSlot u).rows ∪ {addr u}` holds a pointer
in fields `0..5` into `(pgSlot u).rows`. Enables replacing `(pgSlot u).rows` with a fresh page
in `updateUHeaderAndExt` without breaking `BucketRep.closedNonFleet6`. -/
def PagesIsolated {S : PhysSecondary hp X} (addr : ℕ → ℕ) (pgSlot : ℕ → PageSlot)
    (owned : Rows 12) (resSet : Finset ℕ) (slot : ℕ → Slot S) (liveNodes : List ℕ) : Prop :=
  ∀ u ∈ liveNodes, ∀ j row, owned.lookup j = some row →
    j ∉ fleetKeys resSet slot → j ∉ (pgSlot u).rows.keys → j ≠ addr u →
    ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 → a0 ∉ (pgSlot u).rows.keys

/-- `PagesIsolated` is preserved when adding a fresh node `uNew` (with optional pre-absorbed
disjoint page `pgNew`) via `allocDirNode_runs`. -/
theorem PagesIsolated.of_add_node {S : PhysSecondary hp X}
    {c c' : Registry.Native.Directory} {e : Registry.Native.Extra}
    {addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ}
    {pgSlot : ℕ → PageSlot} {point : ℕ → Point} {tag : Point → ℕ}
    {tickets ownedOld pgNew ownedR regRows owned' : Rows 12}
    {resSet lineSet : Finset ℕ} {slot : ℕ → Slot S}
    {nodeArW lineArW : Word} {nodeOrder lineOrder : List ℕ}
    {db : BucketMemory.State V} {bounds : RecordKeys.Bounds} {liveNodes : List ℕ}
    {uNew r loE hiE aHdr arity : ℕ} {dirW pgArW : Word} {lo hi : RecordKeys.Key}
    (newPgSlot : PageSlot)
    (hpgRowsEq : newPgSlot.rows = pgNew)
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets ownedOld
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hiso : PagesIsolated addr pgSlot ownedOld resSet slot liveNodes)
    (huFresh : uNew ∉ liveNodes)
    (hpgDisOld : pgNew.Disjoint ownedOld)
    (hrNotMid : r ∉ (pgNew ∪ ownedOld).keys)
    (hloNotMid : loE ∉ (pgNew ∪ ownedOld).keys)
    (hhiNotMid : hiE ∉ (pgNew ∪ ownedOld).keys)
    (hownRKeys : ownedR.keys = {aHdr}) (hownRDisMid : ownedR.Disjoint (pgNew ∪ ownedOld))
    (hregDisMid : regRows.Disjoint (pgNew ∪ ownedOld))
    (hown'Keys : owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ (pgNew ∪ ownedOld).keys)))))
    (hown'Old : ∀ j ∈ (pgNew ∪ ownedOld).keys, owned'.lookup j = (pgNew ∪ ownedOld).lookup j)
    (hnodeU : NodeAt12 c' (Function.update addr uNew r) (Function.update loExt uNew loE)
      (Function.update hiExt uNew hiE) tickets owned' uNew dirW pgArW arity lo hi)
    (hbkt' : BucketRep S c' (Registry.Native.moreExtra e (.head uNew)) (Function.update addr uNew r) point
      owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) db)
    (hregCl6 : ∀ j ∈ regRows.keys, ∀ row, owned'.lookup j = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a → a ∈ regRows.keys ∪ {r})
    (hdirIn : ∀ a, dirW = .ptr a → a ∈ pgNew.keys)
    (hpgArIn : ∀ a, pgArW = .ptr a → a ∈ pgNew.keys)
    (hpgNewPtrs : ∀ j row, pgNew.lookup j = some row →
      ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 →
        a0 ∈ pgNew.keys ∪ tickets.keys ∪ liveNodes.toFinset.image addr) :
    PagesIsolated (Function.update addr uNew r) (Function.update pgSlot uNew newPgSlot)
      owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (uNew :: liveNodes) := by
  let slot' := Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩
  have hmidKeys : (pgNew ∪ ownedOld).keys = pgNew.keys ∪ ownedOld.keys := Finmap.keys_union ..
  have hrNotOld : r ∉ ownedOld.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hrNotPg : r ∉ pgNew.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hloNotOld : loE ∉ ownedOld.keys := fun hm => hloNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hhrNotRes : r ∉ resSet := fun hm => by
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (hs.resEq ▸ hm)
    have : addr v ∈ ownedOld.keys :=
      (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [nodeOwnKeys]⟩))))).1
    exact hrNotOld (heq ▸ this)
  have hflKeys' : fleetKeys (insert r resSet) slot' = ownedR.keys ∪ fleetKeys resSet slot := by
    unfold fleetKeys
    rw [Finset.biUnion_insert]; simp only [slot', Function.update_self]
    congr 1; refine Finset.biUnion_congr rfl fun s0 hs0 => ?_
    have hne : s0 ≠ r := fun eq => hhrNotRes (eq ▸ hs0)
    simp [Function.update_of_ne hne]
  have htkSubOld : tickets.keys ⊆ ownedOld.keys := fun x hx => by
    obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hx)
    exact Finmap.mem_of_lookup_eq_some (hs.ticketsSub x r0 rd0)
  intro v hv j row rd hjNF hjNotPg hjNeAddr f a0 hf
  have hjNotOwnR : j ∉ ownedR.keys := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_left _ hm)
  have hjIn : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  rw [hown'Keys] at hjIn
  simp only [Finset.mem_insert, Finset.mem_union, hmidKeys, hjNotOwnR, false_or] at hjIn
  rcases List.mem_cons.mp hv with rfl | hvOld
  · -- `v = uNew`: `(pgSlot' uNew).rows = pgNew`, `addr' uNew = r`
    simp only [Function.update_self, hpgRowsEq] at hjNotPg hjNeAddr ⊢
    rcases hjIn with rfl | rfl | rfl | hjReg | hjPg | hjOld
    · exact (hjNeAddr rfl).elim
    · have hlk := hnodeU.loKey; rw [Function.update_self] at hlk
      have htkA : a0 ∈ tickets.keys := hlk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (htkSubOld htkA))
    · have hhk := hnodeU.hiKey; rw [Function.update_self] at hhk
      have htkA : a0 ∈ tickets.keys := hhk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (htkSubOld htkA))
    · rcases Finset.mem_union.mp (hregCl6 j hjReg row rd f a0 hf) with haR | haSelf
      · exact fun hm => hregDisMid a0 (Finmap.mem_keys.mp haR) (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp hm)))
      · rw [Finset.mem_singleton.mp haSelf]; exact hrNotPg
    · exact (hjNotPg hjPg).elim
    · have rdOld : ownedOld.lookup j = some row := by
        have h1 := hown'Old j (hmidKeys ▸ Finset.mem_union_right _ hjOld)
        rw [h1, Finmap.lookup_union_right (fun hm => hpgDisOld j hm (Finmap.mem_keys.mp hjOld))] at rd
        exact rd
      have haOld : a0 ∈ ownedOld.keys := hs.bkt.closed6 j row rdOld f a0 hf
      exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp haOld)
  · -- `v ∈ liveNodes`, `v ≠ uNew`
    have hvu : v ≠ uNew := fun eq => huFresh (eq ▸ hvOld)
    simp only [Function.update_of_ne hvu] at hjNotPg hjNeAddr ⊢
    have hpgVSubOld : (pgSlot v).rows.keys ⊆ ownedOld.keys := fun x hx =>
      (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvOld, Finset.mem_union_right _ hx⟩))))).1
    have hpgVDisTk : Disjoint (pgSlot v).rows.keys tickets.keys :=
      (hs.ticketsDisjStruct.mono_right (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvOld, Finset.mem_union_right _ hx⟩)))).symm
    rcases hjIn with rfl | rfl | rfl | hjReg | hjPg | hjOld
    · -- `j = r`
      obtain ⟨rRow, hrRd, hr0, hr3, hr4, hr5, _, _, _, _, _⟩ := hnodeU.hdr
      rw [Function.update_self] at hrRd hr5
      have hrEq : row = rRow := Option.some.inj (rd.symm.trans hrRd)
      subst row
      obtain ⟨_, _, ⟨rH, rdH, hH1, hH2⟩, _⟩ := S.header_mem (hbkt'.fleet.slots j (Finset.mem_insert_self j _))
      have hHEq : rH = rRow := Option.some.inj (rdH.symm.trans hrRd)
      subst rH
      simp only [Function.update_self] at hH1 hH2
      fin_cases f
      · have h0 : rRow 0 = .ptr a0 := hf; rw [hr0] at h0
        exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp (hdirIn a0 h0)) (Finmap.mem_keys.mp (hpgVSubOld hm))
      · have h1 : rRow 1 = .ptr a0 := hf; rw [hH1] at h1; cases h1
        exact fun hm => hownRDisMid aHdr (Finmap.mem_keys.mp (hownRKeys ▸ Finset.mem_singleton_self aHdr))
          (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hpgVSubOld hm))))
      · have h2 : rRow 2 = .ptr a0 := hf; rw [hH2] at h2; cases h2
        exact fun hm => hownRDisMid aHdr (Finmap.mem_keys.mp (hownRKeys ▸ Finset.mem_singleton_self aHdr))
          (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hpgVSubOld hm))))
      · have h3 : rRow 3 = .ptr a0 := hf; rw [hr3] at h3; cases h3
      · have h4 : rRow 4 = .ptr a0 := hf; rw [hr4] at h4
        exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp (hpgArIn a0 h4)) (Finmap.mem_keys.mp (hpgVSubOld hm))
      · have h5 : rRow 5 = .ptr a0 := hf; rw [hr5] at h5; cases h5
        exact fun hm => hloNotOld (hpgVSubOld hm)
    · have hlk := hnodeU.loKey; rw [Function.update_self] at hlk
      have htkA : a0 ∈ tickets.keys := hlk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm htkA
    · have hhk := hnodeU.hiKey; rw [Function.update_self] at hhk
      have htkA : a0 ∈ tickets.keys := hhk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm htkA
    · rcases Finset.mem_union.mp (hregCl6 j hjReg row rd f a0 hf) with haR | haSelf
      · exact fun hm => hregDisMid a0 (Finmap.mem_keys.mp haR) (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hpgVSubOld hm))))
      · rw [Finset.mem_singleton.mp haSelf]; exact fun hm => hrNotOld (hpgVSubOld hm)
    · have rdPg : pgNew.lookup j = some row := by
        have h1 := hown'Old j (hmidKeys ▸ Finset.mem_union_left _ hjPg)
        rw [h1, Finmap.lookup_union_left (Finmap.mem_keys.mp hjPg)] at rd; exact rd
      have haP := hpgNewPtrs j row rdPg f a0 hf
      rcases Finset.mem_union.mp haP with hPT | hAddr
      · rcases Finset.mem_union.mp hPT with hP | hT
        · exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hP) (Finmap.mem_keys.mp (hpgVSubOld hm))
        · exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm hT
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hAddr
        have hwL := List.mem_toFinset.mp hw
        by_cases hvw : w = v
        · subst hvw; exact fun hm => Finset.disjoint_left.mp (hs.nodePageDisjHdr w hwL) (by simp) hm
        · exact fun hm => Finset.disjoint_left.mp (hs.nodeOwnDisj w hwL v hvOld hvw) (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hm)
    · have rdOld : ownedOld.lookup j = some row := by
        have h1 := hown'Old j (hmidKeys ▸ Finset.mem_union_right _ hjOld)
        rw [h1, Finmap.lookup_union_right (fun hm => hpgDisOld j hm (Finmap.mem_keys.mp hjOld))] at rd; exact rd
      have hjNFOld : j ∉ fleetKeys resSet slot := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_right _ hm)
      exact hiso v hvOld j row rdOld hjNFOld hjNotPg hjNeAddr f a0 hf

/-- `PagesIsolated` is preserved across ANY `NonFleetKept` operation (`polyNavSplits`,
`polyNavDeleteLine`, `polyNavRetire`, etc.) when the registry extra fields `e` are all `.nil`. -/
theorem PagesIsolated.of_nonFleetKept {S : PhysSecondary hp X}
    {c : Registry.Native.Directory} {e : Registry.Native.Extra}
    {addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ}
    {pgSlot : ℕ → PageSlot} {point : ℕ → Point} {tag : Point → ℕ}
    {tickets owned owned' : Rows 12} {resSet lineSet : Finset ℕ}
    {slot slot' : ℕ → Slot S} {nodeArW lineArW : Word} {nodeOrder lineOrder : List ℕ}
    {db db' : BucketMemory.State V} {bounds : RecordKeys.Bounds} {liveNodes : List ℕ}
    (hs : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hbkt' : BucketRep S c e addr point owned' resSet slot' db')
    (hkept : NonFleetKept c resSet slot slot' owned owned')
    (heNil : ∀ k ref i, e k ref i = .nil)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes) :
    PagesIsolated addr pgSlot owned' resSet slot' liveNodes := by
  intro u hu j row rd hjNF hjNotPg hjNeAddr f a0 hf
  by_cases hjArea : j ∈ c.areaAll
  · -- `j = c.link k ref` for some lane `k` and `ref ∈ c.nodes.live`
    have hlinkMem : ∃ k : Registry.Native.Lane, ∃ ref ∈ c.nodes.live, j = c.link k ref := by
      simp only [Registry.Native.Directory.areaAll, Registry.Native.Directory.area,
        Finset.mem_union, Finset.mem_image] at hjArea
      rcases hjArea with (⟨r, hr, eq⟩ | ⟨r, hr, eq⟩) | ⟨r, hr, eq⟩
      · exact ⟨.actual, r, hr, eq.symm⟩
      · exact ⟨.canonical, r, hr, eq.symm⟩
      · exact ⟨.settled, r, hr, eq.symm⟩
    obtain ⟨k, ref, href, rfl⟩ := hlinkMem
    have hlane := hbkt'.reg.lanes k ref href
    have hproj : Barrier.projectRow 6 row =
        Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref := by
      have : (Barrier.projectN 6 owned').lookup (c.link k ref) = some (Barrier.projectRow 6 row) := by
        rw [Barrier.projectN_lookup, rd]; rfl
      exact Option.some.inj (this.symm.trans hlane)
    have hrf : Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref f = .ptr a0 := by
      have := congrFun hproj f; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
    have hcl := hbkt'.regClosed k
    obtain ⟨book, hrep, hscope⟩ := hbkt'.reg.books k
    have hnotPgReg : ∀ (k0 : Option Registry.Native.Lane) (r0 : Incidence.Ref),
        r0 ∈ c.nodes.live → Registry.Native.loc c k0 r0 ∉ (pgSlot u).rows.keys := fun k0 r0 hr0 hm =>
      hs.nodeDisjReg u hu k0 r0 hr0 (Finset.mem_union_right _ hm)
    fin_cases f
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (0 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val_zero, Word.ptr.injEq] at hrf
      subst hrf
      exact hnotPgReg (some k) ((k.get db'.links).next ref) (hcl.1.sends ref href)
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (1 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val_one, Matrix.cons_val_zero, Word.ptr.injEq] at hrf
      subst hrf
      exact hnotPgReg (some k) ((k.get db'.links).prev ref) (hcl.2.sends ref href)
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (2 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val] at hrf
      cases ref with
      | head w => simp [Incidence.Native.aux] at hrf
      | line i =>
        simp only [Incidence.Native.aux, Incidence.Native.ownerWord] at hrf
        cases hown : (k.get db'.links).owner i with
        | none => simp [hown] at hrf
        | some w =>
          simp only [hown, Option.map_some, Option.getD_some, Word.ptr.injEq] at hrf
          subst hrf
          exact hnotPgReg (some k) (.head w) (hscope.neighbors hrep hown).1
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (3 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val, Registry.Native.Directory.tail,
        Matrix.cons_val_zero, Word.ptr.injEq] at hrf
      subst hrf
      exact hnotPgReg none ref href
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (4 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val, Registry.Native.Directory.tail, heNil] at hrf
      cases hrf
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (5 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val, Registry.Native.Directory.tail, heNil] at hrf
      cases hrf
  · have hjMemNF' : j ∈ owned'.keys \ fleetKeys resSet slot' :=
      Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd), hjNF⟩
    have hjMemNF : j ∈ owned.keys \ fleetKeys resSet slot := hkept.keys_eq ▸ hjMemNF'
    have rdOld : owned.lookup j = some row := (hkept.lookup_eq j hjMemNF hjArea).symm.trans rd
    exact hiso u hu j row rdOld (Finset.mem_sdiff.mp hjMemNF).2 hjNotPg hjNeAddr f a0 hf

end PhysPreds

end DCH.Unified.Bootstrap.PolyNavZipper
