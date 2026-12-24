module

public import DCH.Unified.Merger.MergerBands.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Update
open SymbolicApply SymbolicBridgeSearch
abbrev Candidate := Option (ℕ × SymbolicApply.SymShortcut)

structure Edit where
  patch : List (ℕ × PerturbCmp.TaggedPoint)
  c0 : Candidate
  c1 : Candidate
  c2 : Candidate
  retired : List ℕ
  hdr : Option ℕ

def Edit.heap (e : Edit) (h : Rows 10) :=
  applyResultHeap e.c0 e.c1 e.c2 e.retired e.hdr e.patch h

structure Edit.Ready (e : Edit) (pool : Finset Point) (s : Store ApplyRegs 10) : Prop where
  points : ∀ y ∈ e.patch, y.2 ∈ activePool pool
  candidates : ∀ x ∈ e.c0.toList ++ e.c1.toList ++ e.c2.toList,
    x.2.a ∈ activePool pool ∧ x.2.b ∈ activePool pool
  first : s.reg applyPatchHeadReg = patchNextWord e.patch
  old : s.reg applyOldRoofReg = Arena.front e.retired .nil
  header : match e.hdr with
    | none => s.reg applyRoofHdrReg = .nil
    | some i => s.reg applyRoofHdrReg = .ptr i ∧ i ∈ s.heap ∧ i ∉ e.retired ∧
        i ∉ e.patch.map Prod.fst ∧ ∀ a k, e.c1 = some (a,k) → i ≠ a
  left : CandStored s.heap (s.reg (applyMarkEmbed cand0Reg)) e.c0
  mid : CandStored s.heap (s.reg (applyMarkEmbed cand1Reg)) e.c1
  right : CandStored s.heap (s.reg (applyMarkEmbed cand2Reg)) e.c2
  rows : PatchListRows s.heap (patchNextWord e.patch) e.patch
  unique : e.retired.Nodup
  owns : SymbolicClip.OwnershipRows s.heap e.retired
  dis : ∀ a ∈ e.retired, a ∉ e.patch.map Prod.fst
  away : ∀ a k, e.c1 = some (a,k) → a ∉ e.patch.map Prod.fst
  outside : ∀ a k, e.c1 = some (a,k) → a ∉ e.retired
  bound : e.retired.length ≤ 3*(e.patch.length+1)

def Applied (e : Edit) (h g : Rows 10) (t : PerturbCmp.Params) :=
  ∀ (S T U : Finset Point) (H : Finset Shortcut) (c : ApplyShortcuts.Cursor)
    (L : List Point) (addr : Shortcut → ℕ),
    ApplyShortcuts.Rep S T H c.chain → (c.view L).Valid T U →
    upperClosure U ⊆ upperClosure T →
    (∀ x ∈ H, ∀ y ∈ H, addr x = addr y → x = y) →
    e.patch.map (fun x => x.2.eval t) = (c.view L).patch →
    CandMatchesAt t addr e.c0 (c.owners L).left →
    CandMatchesAt t addr e.c1 (c.owners L).center →
    CandMatchesAt t addr e.c2 (c.owners L).right →
    let out := ApplyShortcuts.apply c L
    let K := SpliceView.retain H out.discard
    g.keys = (h.keys \ (out.discard.map addr).toList.toFinset) \ e.retired.toFinset ∧
    decodeMarkedPatch t (decodeShortcutWord H addr) g e.patch = out.window ∧
    (DCH.Scan.build (Overlay.allCutSamples
      (decodeMarkedPatch t (decodeShortcutWord H addr) g e.patch))).1 = out.roof ∧
    ApplyShortcuts.Rep S U K out.chain ∧
    (∀ k, k ∈ K ↔ k ∈ H ∧ k.effective U) ∧
    clippedRegion (upperClosure U) K = clippedRegion (upperClosure U) H ∧
    (∀ p : Point, (c.view L).Outside p.1 →
      (p ∈ frontier (clippedRegion (upperClosure U) K) ↔
        p ∈ frontier (clippedRegion (upperClosure T) H))) ∧
    (∀ x, Overlay.Spans (c.view L).patch x → Overlay.roof out.roof x =
      Overlay.roof (UpperChain (Overlay.discretize U K)) x) ∧
    out.visits ≤ 15*(L.length+2)+4 ∧ out.before = c.before ∧ out.after = c.after

structure Query where
  A : SymSearchChain
  B : SymSearchChain
  z : SymSep
  jump : Bypasses
  a : ℕ → ℕ
  b : ℕ → ℕ
  sep : ℕ
  start : SearchPosition

structure Query.Ready (q : Query) (pool : Finset Point) (s : Store SearchRegs 10) : Prop where
  ap : q.A.pointsIn pool
  bp : q.B.pointsIn pool
  zp : ∀ p ∈ q.z.points, p ∈ activePool pool
  left : SearchChainStored s.heap q.a q.A (q.jump false)
  right : SearchChainStored s.heap q.b q.B (q.jump true)
  divider : SymSepRow s.heap q.sep q.z
  u : s.reg srU = .ptr (q.a q.start.left.atIndex)
  v : s.reg srV = .ptr (q.b q.start.right.atIndex)
  z : s.reg srZ = .ptr q.sep
  ul : s.reg srULo = .scalar q.start.left.lo
  uh : s.reg srUHi = .scalar q.start.left.hi
  vl : s.reg srVLo = .scalar q.start.right.lo
  vh : s.reg srVHi = .scalar q.start.right.hi
  valid : ∀ᶠ t in levels, ∃ (U V : Finset Point) (a : SearchChain U) (b : SearchChain V),
    q.A.MatchesAt t a ∧ q.B.MatchesAt t b ∧
    (∀ x ∈ U, x.1 < q.z.evalX t) ∧ (∀ x ∈ V, q.z.evalX t < x.1) ∧
    q.z.denomNeZero t ∧ ∃ i j slope,
      BridgeContacts U V (a.node i).point (b.node j).point slope ∧
      q.start.Valid q.A.length q.B.length i j

def Contact (q : Query) (r : SearchResult) (t : PerturbCmp.Params) :=
  ∀ {U V : Finset Point} (a : SearchChain U) (b : SearchChain V),
    q.A.MatchesAt t a → q.B.MatchesAt t b →
    (∀ x ∈ U, x.1 < q.z.evalX t) → (∀ x ∈ V, q.z.evalX t < x.1) → q.z.denomNeZero t →
    ∀ {i j : ℕ} {slope : ℝ},
      BridgeContacts U V (a.node i).point (b.node j).point slope →
      q.start.Valid q.A.length q.B.length i j →
      r.Valid a b q.start ∧
      let u := (q.A.node r.final.left.atIndex).point.eval t
      let v := (q.B.node r.final.right.atIndex).point.eval t
      BridgeContacts U V u v (edgeSlope u v)

abbrev R := ApplyRegs + SearchRegs
def search : Routine R 10 := Banks.join applyShortcutsRoutine bridgeSearchRoutine srOut
def work (e : Edit) (r : SearchResult) :=
  applyLinearConst * (e.patch.length+1) + 1 + (searchStepClock*r.tests + searchInitClock)

structure Found (e : Edit) (q : Query) (h : Rows 10) (v : Store R 10) (r : SearchResult) : Prop where
  heap : v.heap = e.heap h
  hit : symBridgeLoop q.A q.B q.z q.jump (q.start.size+1) q.start = some r
  left : v.reg (Banks.right ApplyRegs SearchRegs srU) = .ptr (q.a r.final.left.atIndex)
  right : v.reg (Banks.right ApplyRegs SearchRegs srV) = .ptr (q.b r.final.right.atIndex)
  once : r.departures.Nodup
  tests : r.tests = r.departures.length+1
  geometry : ∀ᶠ t in levels, Applied e h v.heap t ∧ Contact q r t

theorem search_runs {e : Edit} {q : Query} {pool : Finset Point}
    {s : Store ApplyRegs 10} {b : Fin SearchRegs → Word}
    (edit : e.Ready pool s) (query : q.Ready pool ⟨b,e.heap s.heap⟩) :
    ∃ v r, search.Runs (Banks.store s.reg b s.heap) v (work e r) s.size ∧ Found e q s.heap v r := by
  obtain ⟨u,go,hu,apply⟩ := applyShortcutsRoutine_sound pool s e.patch e.c0 e.c1 e.c2
    e.retired e.hdr edit.points edit.candidates edit.first edit.old edit.header edit.left
    edit.mid edit.right edit.rows edit.unique edit.owns edit.dis edit.away edit.outside edit.bound
  change u.heap = e.heap s.heap at hu
  rw [← hu] at query
  obtain ⟨r,t,hit,run,heap,left,right,_,_,geom⟩ := bridgeSearchRoutine_sound_uniform
    pool q.A q.B q.z q.jump query.ap query.bp query.zp q.a q.b q.sep ⟨b,u.heap⟩
    query.left query.right query.divider _ q.start (Nat.lt_succ_self _) query.u query.v
    query.z query.ul query.uh query.vl query.vh query.valid
  obtain ⟨z,⟨U,V,a,c,ha,hc,l,d,den,i,j,m,h,ok⟩,sound⟩ := (query.valid.and geom).exists
  have valid := (sound a c ha hc l d den h ok).1
  change t.heap = u.heap at heap
  have le := go.output_size
  refine ⟨_,r,(Banks.runs srOut go run).mono le_rfl (max_le le_rfl le),
    heap.trans hu,hit,(Banks.right_reg ..).trans left,(Banks.right_reg ..).trans right,
    valid.once,valid.tests,?_⟩
  change ∀ᶠ z in levels, Applied e s.heap t.heap z ∧ Contact q r z
  rw [heap]
  exact apply.and geom

end Update
end DCH.Unified.Merger.MergerBands
