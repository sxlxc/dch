module
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseSpace
public import DCH.Unified.Merger.TwoPhaseEngine.AccessColors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open SplitterFast (fastSplitter)
variable {z : SiteData} {p q a b : Word} {rows : List ℕ}

/-- The storage and fingers belonging to the same worklist header. -/
def TreeAt (z : SiteData) (p q : Word) :=
  if z.closed then fastSplitter.closed z.handle z.entries (SplitterIO.allBoth _)
      z.splitterPhi z.storage
  else ∃ phi, FingerTree24SplitJoin.Rep z.handle p q z.entries phi z.storage ∧
    z.splitterPhi = fastSplitter.openPhi z.entries phi

structure Resident (x : Data) (sd : Bool) (base : Heap) (s : State) (z : SiteData) : Prop where
  storage : Seed.Contains z.storage s.heap
  header : ∀ p q l r w, s.heap.lookup z.addr = some (siteRow z p q l r w) →
    TreeAt z p q ∧ ∃ ls rs, Direct.Cursors base l r ls rs
  flags : saved s (arg 1) = {z with closed := true}.flags ∧
    saved s (arg 4) = {z with closed := false}.flags
  lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → s.heap.lookup l.addr = some (lineRow l)
  visible : Access.Supported base z.lo ∧ Access.Supported base z.hi
  ends : ∀ l, l ∈ facingLine z.lo ∨ l ∈ facingLine z.hi →
    Access.Cache base l.a ∧ Access.Cache base l.b
  orient : DisjointCoreTwoPhase.Oriented x sd [z]

theorem isolate (reg : Region s.heap base (z.ids ++ rows)) (sub : Seed.Contains z.storage s.heap)
    (hdr : s.heap.lookup z.addr = some (siteRow z p q a b w)) :
    ∃ g, TieBookWrapper.Split (s.heap.insert z.addr (siteRow z p q a b)) z.storage g ∧
      g.lookup z.addr = some (siteRow z p q a b) ∧
      Region (g.erase z.addr) base (descriptors z ++ rows) ∧
      ∀ i ∈ descriptors z ++ rows, (g.erase z.addr).lookup i = s.heap.lookup i := by
  obtain ⟨f,sp,_⟩ := DisjointCoreFront.separate sub
  have bare : z.addr ∉ z.storage := by
    have nd := (List.nodup_append.mp reg.unique).1
    rw [site_parts] at nd
    exact fun m => (List.nodup_cons.mp nd).1 (List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))
  have cut := swapSplit ((swapSplit sp).insert bare (siteRow z p q a b))
  exact ⟨_,cut,Finmap.lookup_insert _,reg.parent hdr cut⟩

theorem Resident.reads (res : Resident x sd base s z) (pin : PinnedLane x base sd)
    (cache : ∀ v ∈ x.lane sd, Access.Cache base v) (inc : Seed.Contains base g)
    (keep : ∀ i ∈ descriptors z, g.lookup i = s.heap.lookup i) :
    Access.Reads g (x.lane sd) z := by
  refine ⟨fun adj => ⟨(pin.faces cache adj).1.mono inc,(pin.faces cache adj).2.mono inc⟩,?_⟩
  intro l m
  obtain ⟨left,right⟩ := res.ends _ m
  have mem {d : BoundRec} (e : l ∈ facingLine d) : l ∈ d.line := by
    unfold facingLine at e;split at e
    · exact e
    contradiction
  have ml := m.imp mem mem
  have visible : Access.Known base l.a ∧ Access.Known base l.b ∧
      (∀ v ∈ l.hitA, Access.Known base v) ∧ ∀ v ∈ l.hitB, Access.Known base v := by
    rcases m with a|a
    · unfold facingLine at a
      split at a
      next k => exact res.visible.1 k l a
      contradiction
    unfold facingLine at a
    split at a
    next k => exact res.visible.2 k l a
    contradiction
  have in_ : l.addr ∈ descriptors z := by
    rcases ml with a|a
    · simp [descriptors,show z.lo.line = some l from a]
    simp [descriptors,show z.hi.line = some l from a]
  have read {v} (a : Access.Known base v) : SymbolicCreate.TaggedPointRow g v.cache v.point := by
    obtain ⟨_,rd,payload⟩ := a
    exact ⟨_,inc _ _ rd,payload⟩
  exact ⟨(keep _ in_).trans (res.lines _ ml),left.mono inc,right.mono inc,
    fun _ e => read (visible.2.2.1 _ e),fun _ e => read (visible.2.2.2 _ e)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
