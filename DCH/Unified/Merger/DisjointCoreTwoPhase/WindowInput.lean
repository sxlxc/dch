module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Intervals
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WindowCursors
public import DCH.Unified.Merger.DisjointCoreWindow.SpliceOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DisjointCoreWindow Filter PerturbCmp
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name)

structure WindowData where
  lane : Bool → List Loc
  exteriorSites : Bool → List SiteData
  windowSites : List SiteData
  entries : GuardWindowBridge.Schedule.Entries
  directory : Heap
  head : Word

def WindowData.reserve (d : WindowData) := archiveReserve (d.exteriorSites false) +
  archiveReserve (d.exteriorSites true) + archiveReserve d.windowSites

structure Spliced (d : WindowData) (J : Inputs) (G : Finset Point) (oldReserve : ℕ) : Prop where
  lanes : ∀ b, (d.lane b).map Loc.point = source J G b
  records : SavedTape d.directory d.head d.entries
  small : d.windowSites.length ≤ 32
  reserve : d.reserve = oldReserve

theorem window_data {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point}
    {u u' : Name} {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap}
    {t : Store R_win 10} {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}
    (out : SpliceOutput D r I K u u' cost b p xs J G flip pkt h f x a lo hi t) :
    ∃ d, Spliced d J G x.reserve ∧ d.lane (!b) = x.lane (!b) ∧
      d.windowSites = (extracted t x.both).map unowned ∧
      (∀ side, d.exteriorSites side = exterior t (x.archive side)) ∧
      ∃ core, Split t.heap core (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
        ArchivePath.Chains core (fun side => (d.exteriorSites side).map SiteData.addr) := by
  obtain ⟨pre,post,vs,_,_,_,points,_⟩ := out.names.edit
  obtain ⟨core,g,_,_,_,es,part,sep,chain,_,_,_,tape,_⟩ := out.frame
  let d : WindowData := ⟨fun side => if side = b then pre ++ [lo] ++ vs ++ hi :: post
    else x.lane side,fun side => exterior t (x.archive side),
    (extracted t x.both).map unowned,es,g,(mainBank t).reg 19⟩
  refine ⟨d,⟨?_,tape,?_,out.reserve⟩,?_,rfl,fun _ => rfl,core,part,sep,chain⟩
  · intro side
    by_cases eq : side = b
    · simpa [d,eq] using points
    have diff : side = !b := by cases side <;> cases b <;> simp_all
    rw [diff]
    simpa [d] using out.names.other
  · simpa [d] using out.small
  simp [d]

def Worklist (h : Heap) : List SiteData → Prop
  | [] => True
  | z::xs => (∃ p q l r a b,
      h.lookup z.addr = some (siteRow z p q l r (front (xs.map SiteData.addr))) ∧
      h.lookup z.lo.addr = some (boundRow z.lo a) ∧ h.lookup z.hi.addr = some (boundRow z.hi b)) ∧
    Worklist h xs

def retiredSlot := cell 29

structure OpenedSite (s : State) (lane : Bool → List Loc) (z : SiteData) : Prop where
  plain : z.owner = none
  separate : z.addr ≠ z.lo.addr ∧ z.addr ≠ z.hi.addr ∧ z.lo.addr ≠ z.hi.addr
  lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → s.heap.lookup l.addr = some (lineRow l)
  inner : z.inner.Sublist (lane z.polarity)
  length : z.keys.length = z.inner.length
  tree : ∃ f, Split s.heap z.storage f ∧ Reads (f.erase z.addr) (lane z.polarity) z ∧
    ∃ p q l r w, f.lookup z.addr = some (siteRow z p q l r w) ∧
      if z.closed then ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage
      else ∃ n, FingerTree24SplitJoin.Rep z.handle p q z.entries n z.storage ∧
        z.splitterPhi = fastSplitter.openPhi z.entries n

structure OpenedFrame (s : State) (d : WindowData) (J : Inputs) (G : Finset Point)
    (oldReserve : ℕ) (opened : List SiteData) : Prop extends Spliced d J G oldReserve where
  exterior : ArchivePath.Chains s.heap (fun side => (d.exteriorSites side).map SiteData.addr)
  tape : Seed.Contains d.directory s.heap
  directory : saved s (cell 33) = d.head
  headers : (opened.map SiteData.addr).Perm (d.windowSites.map SiteData.addr)
  rows : Worklist s.heap opened
  head : s.reg (port 0) = front (opened.map SiteData.addr)
  initial : saved s (arg 3) = .nil
  zero : saved s (arg 9) = .nil
  retired_nil : saved s retiredSlot = .nil
  jobs_nil : saved s (cell 25) = .nil
  retained_nil : saved s (cell 31) = .nil
  forward_nil : saved s (cell 24) = .nil
  previous_nil : saved s (arg 2) = .nil
  emit_blank : ∀ i : Fin 10, i.val < 3 → saved s (Emit.source i) = .nil
  events_nil : saved s (Emit.source 3) = .nil
  flags : ∀ z ∈ opened, saved s (arg 1) = {z with closed := true}.flags ∧
    saved s (arg 4) = {z with closed := false}.flags
  distinct : (opened.flatMap SiteData.ids).Nodup
  tape_off : ∀ i ∈ opened.flatMap SiteData.ids, i ∉ d.directory
  sites : ∀ z ∈ opened, OpenedSite s d.lane z
  chains : ∀ᶠ τ in PerturbCmp.levels, ∀ b,
    ChainAt (d.lane b) τ ((painted τ J G).side b).toFinset
  live : ∃ x : Data, x.lane = d.lane ∧ (∀ b, Direct.Live x s.heap b) ∧
    ∀ z ∈ opened, ∀ back, (boundary z back).kind ≠ .inverted → ∃ pre vs post,
    d.lane (!z.polarity) = pre ++ vs ++ post ∧
    field s.heap z.addr (outer back) =
      (if back then Direct.last (pre ++ vs) else Direct.first (vs ++ post)) ∧
    field s.heap (boundary z back).addr 3 =
      (if back then Direct.last pre else Direct.first post)

theorem OpenedFrame.slices {s d J G old opened}
    (input : OpenedFrame s d J G old opened) :
    ∃ x : Data, x.lane = d.lane ∧ (∀ b, Direct.Live x s.heap b) ∧
    ∀ z ∈ opened, ∀ back, (boundary z back).kind ≠ .inverted → ∃ pre vs post,
      x.lane (!z.polarity) = pre ++ vs ++ post ∧
      Path s.heap back (field s.heap (boundary z back).addr 3) (field s.heap z.addr (outer back))
        (if back then (Direct.points x (!z.polarity) true vs).reverse
         else Direct.points x (!z.polarity) false vs) ∧
      sliceLen s.heap (back,z) = vs.length := by
  obtain ⟨x,eq,live,cursors⟩ := input.live
  refine ⟨x,eq,live,?_⟩
  intro z m back ordinary
  obtain ⟨pre,vs,post,e,hd,bd⟩ := cursors z m back ordinary
  rw [← eq] at e
  refine ⟨pre,vs,post,e,?_⟩
  simp only [sliceLen,hd,bd]
  cases back
  · have p := (live _).forward e
    exact ⟨p,by simpa [Direct.points] using p.measure⟩
  have p := ((live _).backward e).1
  exact ⟨p,by simpa [Direct.points] using p.measure⟩

theorem OpenedFrame.length {s d J G oldReserve opened}
    (h : OpenedFrame s d J G oldReserve opened) : opened.length ≤ 32 := by
  have len := h.headers.length_eq
  simp only [List.length_map] at len
  exact len.trans_le h.small

end DCH.Unified.Merger.DisjointCoreTwoPhase
