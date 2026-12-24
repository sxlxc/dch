module

public import DCH.Kinetic.CleanJoin
public import DCH.Kinetic.ThreadIndex

/-! A primary block carries the maintained Join--Delete form, base-record
live flags and the searchable root index. Its bank omits cumulative time
and work counters; calls start with zero counters. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.BlockState

open JoinDelete Merger CleanBlock ChainTree Finset Cslib.Algorithms.Lean

structure Core {σ : Type} (rep : σ → Inputs → LocatorTable → Prop) where
  form : Form
  count : ℕ
  tree : Node σ
  live : Point → Bool
  index : Index
  generated : Generated form count
  valid : tree.Valid rep
  fits : form.Fits true tree
  cap : tree.store.card ≤ count
  root : RootLive (bare tree) live
  indexed : TreeRep index (remaining live tree.store)
  threads : Threaded.Index
  threaded : Threaded.Rep threads (remaining live tree.store)
  arena : threads.next+hidden (remaining live tree.store) ≤ count

def Core.lines {σ rep} (b : Core (σ := σ) rep) := remaining b.live b.tree.store

def Core.funds {σ rep} (φ : σ → ℕ) (C : ℕ) (b : Core (σ := σ) rep) : ℤ :=
  (bare b.tree).account φ C b.live + 27*(ChainTree.hidden b.lines : ℤ)

theorem Core.nonnegative {σ rep} (φ : σ → ℕ) (C : ℕ) (b : Core (σ := σ) rep) : 0 ≤ b.funds φ C := by
  have h₁ := b.tree.credit_nonneg b.live
  have h₂ := b.tree.internalCredit_nonneg b.live
  have bank : 0 ≤ b.tree.totalCredit b.live := by unfold Node.totalCredit; omega
  unfold funds TraversalState.account
  change 0 ≤ (0+(b.tree.potential φ:ℤ)+0+((C:ℤ)+1)*b.tree.totalCredit b.live) + 27*(ChainTree.hidden b.lines:ℤ)
  positivity

theorem Core.fit {σ rep} (b : Core (σ := σ) rep) : b.lines.card ≤ b.count :=
  (card_filter_le ..).trans b.cap

theorem core_count_pos {f n} (g : Generated f n) : 0 < n := by
  induction g with
  | singleton => decide
  | join _ _ a b => omega

def Core.space {σ rep} (ops : Operations σ) (b : Core (σ := σ) rep) :=
  b.tree.nodes + b.tree.entries + b.tree.cacheSpace ops + indexSpace b.index + b.count + Threaded.space b.threads + 3

theorem Core.space_bound {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (b : Core (σ := σ) rep) :
    b.space ops ≤ 22*(C+1)*b.count := by
  have used := checked_space hs b.generated b.tree b.valid b.fits b.cap
  have tree := index_space b.indexed
  have lin := b.fit
  have pos := core_count_pos b.generated
  change indexSpace b.index ≤ 2*b.lines.card at tree
  have aux := Threaded.space_le b.threaded
  have arena := b.arena
  change Threaded.space b.threads ≤ b.threads.next + 2*b.lines.card+1 at aux
  unfold space
  nlinarith [Nat.zero_le (C*b.count)]

theorem singleton_chain (p : Point) : UpperChain {p} = [p] := by
  have verts : vertexFinset {p} = {p} := by
    ext q; rw [mem_vertexFinset,mem_singleton]
    constructor
    · exact fun h => mem_singleton.mp (upperVertices_subset _ h)
    · intro eq
      subst q
      obtain ⟨a⟩ := rightAnswer_exists {p} (singleton_nonempty _) 0
      have eq : a.line = p := mem_singleton.mp a.stored
      simpa only [eq] using a.rightActive.vertex a.stored
  simp [UpperChain,verts]

def singleton {σ} (rep : σ → Inputs → LocatorTable → Prop) (p : Point) : Core rep :=
  let t : Node σ := .leaf [p]
  let ix := (build ([⟨none,p,none⟩] : List Neighbors)).1
  have store : t.store = {p} := by simp [t,Node.store]
  have eq : remaining allLive t.store = {p} := by simp [remaining,allLive,store]
  ⟨.leaf,1,t,allLive,ix,.singleton,
    by change [p] = UpperChain t.store; rw [store,singleton_chain],trivial,by simp [store],
    fun _ _ => rfl,by
      rw [eq]; change sequence ix = _
      rw [(build_ok _).1]
      simp [chainRecords,singleton_chain,links],
    (Threaded.load [p]).ret,by simpa [eq,singleton_chain] using (Threaded.load_ok {p}).1,
    by simp [eq,Threaded.load,ChainTree.hidden,singleton_chain]⟩

theorem singleton_funds {σ} (rep : σ → Inputs → LocatorTable → Prop) (p : Point) (φ : σ → ℕ) (C : ℕ) :
    (singleton rep p).funds φ C = 6*((C:ℤ)+1) := by
  simp [Core.funds,singleton,Core.lines,remaining,show allLive = fun _ => true from rfl,bare,TraversalState.account,Node.potential,Node.totalCredit,
    Node.credit,Node.internalCredit,Node.store,leafCredit,levelCredit,liveCount,deadCount,ChainTree.hidden,singleton_chain]
  ring

def rawTime {σ} (s : TraversalState σ) := s.mergerTime+s.mergerUnits

theorem account_split {σ} (φ : σ → ℕ) (C : ℕ) (live : Point → Bool) (s : TraversalState σ) :
    s.account φ C live = (rawTime s:ℤ) + (bare s.tree).account φ C live := by
  simp [rawTime,TraversalState.account,bare]; ring

end DCH.Kinetic.BlockState
