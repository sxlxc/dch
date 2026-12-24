module

public import DCH.Parametric.MutableEpoch

/-! Every actual report creates at most two endpoint keys per born
chunk. Structural validity and the endpoint-cell cache are carried
through intermediate promotions independently of the secondary payload. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance IntervalTree.BTree Cslib.Algorithms.Lean
open scoped Classical

variable {V : Type} {E : ℕ→ℕ}

def keySize (s : Mutable V) := s.endpoints.root.forget.keys.length
def TreeReady (g : ℕ) (s : Mutable V) := s.endpoints.Valid g ∧ s.Valid

theorem grow_key {g} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (s : Mutable V)
    (ok : TreeReady g s) (x : ℝ) :
    let t := (insertKey hp g point s x).ret
    TreeReady g t ∧ keySize t ≤ keySize s+1 := by
  let z := Addressed.putExtent g x s.endpoints s.extents
  let added := (Addressed.add g x s.endpoints).ret.1
  have fields := Addressed.putExtent_ok hg x s.endpoints ok.1 s.extents ok.2
  have correct := (Addressed.add_valid hg x s.endpoints ok.1).1
  have tree : z.ret.1.1=added := congrArg Prod.fst fields.1
  have sim : added.root.forget=(Cached.Root.add g x s.endpoints.root.forget).ret := (Addressed.add_sim ..).1
  have newKeys := (Cached.Root.step hg x s.endpoints.root.forget ok.1.1).2.1
  have bounded : added.root.forget.keys.length ≤ s.endpoints.root.forget.keys.length+1 := by
    have nd := (Cached.Root.bounds hg added.root.forget correct.1).2.2
    rw [←List.toFinset_card_of_nodup nd]
    have sub : added.root.forget.keys.toFinset ⊆ (x::s.endpoints.root.forget.keys).toFinset := by
      intro k mk; rw [List.mem_toFinset,sim,newKeys] at mk
      exact List.mem_toFinset.mpr (List.mem_cons.mpr mk)
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  exact ⟨⟨by change z.ret.1.1.Valid g; rw [tree]; exact correct,fields.2.1⟩,
    by change z.ret.1.1.root.forget.keys.length ≤ _; rw [tree]; exact bounded⟩

theorem grow_stream {g} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (s : Mutable V)
    (ok : TreeReady g s) (xs : List ℝ) :
    let t := (keys hp g point s xs).ret
    TreeReady g t ∧ keySize t ≤ keySize s+xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨ok,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨first,bound⟩ := grow_key hg hp point s ok x
    obtain ⟨later,paid⟩ := ih _ first
    exact ⟨later,by change keySize (keys hp g point (insertKey hp g point s x).ret xs).ret ≤ keySize s+(xs.length+1); omega⟩

theorem handles_untouched (hp : VerticalHeap V E) (point : ℕ→Point) (s : Mutable V) (xs : List Edit) :
    let t := (writeAll hp point s xs).ret
    t.endpoints=s.endpoints ∧ t.extents=s.extents := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ih _

theorem reports_untouched (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V) (xs : List Payload) :
    let t := (writeReports hp point tag s xs).ret
    t.endpoints=s.endpoints ∧ t.extents=s.extents := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r xs ih =>
    let mid := (writeChunk hp point tag s r.range r.arcs).ret
    have one : mid.endpoints=s.endpoints ∧ mid.extents=s.extents := by
      cases f : (location s (Sentinels.encode r.range.lo) (Sentinels.encode r.range.hi)).ret with
      | none => simp [mid,writeChunk,f]
      | some u => simpa only [mid,writeChunk,f] using handles_untouched hp point s (blockEdits tag r.range u r.arcs)
    exact ⟨(ih mid).1.trans one.1,(ih mid).2.trans one.2⟩

theorem transaction_keys {g} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable V) (ok : TreeReady g s) (retire : List ℕ) (xs : List Payload) :
    let t := (transact hp point tag g s retire xs).ret
    TreeReady g t ∧ keySize t ≤ keySize s+2*xs.length := by
  let m := (keys hp g point s (endpointStream xs)).ret
  let a := (writeAll hp point m (retiredRows retire)).ret
  have kept := handles_untouched hp point m (retiredRows retire)
  have out := reports_untouched hp point tag a xs
  let t := (transact hp point tag g s retire xs).ret
  have tree : t.endpoints=m.endpoints := out.1.trans kept.1
  have fields : t.extents=m.extents := out.2.trans kept.2
  have ⟨valid,bound⟩ := grow_stream hg hp point s ok (endpointStream xs)
  have eq : (endpointStream xs).length=2*xs.length := by simp [endpointStream,List.length_flatMap,Nat.mul_comm]
  change keySize m ≤ _ at bound; rw [eq] at bound
  exact ⟨⟨tree ▸ valid.1,by change ∀ z ∈ t.endpoints.root.sites,t.extents z.addr=z; rw [tree,fields]; exact valid.2⟩,
    by change t.endpoints.root.forget.keys.length ≤ _; rw [tree]; exact bound⟩

theorem report_length (l r : Option Point) (ps : List Piece) : (reports l r ps).length=ps.length := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih => simp only [reports_cons,List.length_cons,ih]

theorem promote_keys {g} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable V) (ok : TreeReady g s) (zs : List Promotion) :
    let t := (publishAll hp point tag g s zs).ret
    TreeReady g t ∧ keySize t ≤ keySize s+2*issued zs := by
  induction zs generalizing s with
  | nil => exact ⟨ok,le_rfl⟩
  | cons z zs ih =>
    let m := (Maintenance.promotion g hp point tag s z).ret
    obtain ⟨one,bound⟩ := transaction_keys hg hp point tag s ok (retiredHandles tag z) (reports none none z.issued.born)
    change keySize m ≤ _ at bound; rw [report_length] at bound
    obtain ⟨good,more⟩ := ih m one
    exact ⟨good,by change keySize (publishAll hp point tag g m zs).ret ≤ keySize s+2*(z.issued.born.length+issued zs); omega⟩

theorem add_keys {σ rep dep g} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable V) (ok : TreeReady g s) (z : Added (σ:=σ) rep dep) :
    keySize (applyAdded hp point tag g s z).ret ≤ keySize s+2*z.issues := by
  let m := (transact hp point tag g s [] (reports none none z.singleton.born)).ret
  obtain ⟨one,bound⟩ := transaction_keys hg hp point tag s ok [] (reports none none z.singleton.born)
  change keySize m ≤ _ at bound; rw [report_length] at bound
  have more := (promote_keys hg hp point tag m one z.joins).2
  change keySize (publishAll hp point tag g m z.joins).ret ≤ keySize s+2*(z.singleton.born.length+issued z.joins)
  omega

theorem erase_keys {σ rep dep g} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable V) (ok : TreeReady g s) (z : Removed (σ:=σ) rep dep) :
    keySize (applyRemoved hp point tag g s z).ret ≤ keySize s+2*z.issues := by
  cases p : z.patch with
  | none => simp [applyRemoved,p,Removed.issues,keySize,Maintenance.discard]
  | some a =>
    have bound := (transaction_keys hg hp point tag s ok (a.retired.flatMap (fun c => c.points.map tag)) (patchNew a)).2
    rw [patchNew,report_length] at bound
    simp only [applyRemoved,p,Removed.issues,Option.map_some,Option.getD_some]; exact bound

end DCH.Parametric.Outer.Catalog
