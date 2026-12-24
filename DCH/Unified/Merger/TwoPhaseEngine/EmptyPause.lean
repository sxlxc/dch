module
public import DCH.Unified.Merger.TwoPhaseEngine.CellProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

variable {j : Job S T H} {query : PayloadQuery j.state j.a j.d}

/-- Both sides of the storage exchange, including the popped header.
The new header points to the former head of the closed feed. -/
def Exchange (s t : State) (z y : SiteData) (w : Word) :=
  ∃ g p q l r root phi h, s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
    Split (s.heap.insert z.addr (siteRow z p q l r)) z.storage g ∧ Detached g z ∧
    y = suspend z root phi h ∧ Split t.heap h (Archive.clean g y (saved s (arg 2)) (saved s (arg 3)))

def Parked (x : Data) (sd : Bool) (τ : Params) (s t : State) (j : Job S T H) (w : Word)
    (y : SiteData) (stop : PayloadPause query) :=
  saved t = Function.update (saved s) (arg 3) (.ptr j.z.addr) ∧
  t.reg (port 0) = w ∧ Clean t.heap y ∧ y.lo.matches τ false j.a ∧ y.hi.matches τ true j.d ∧
  DisjointCoreTwoPhase.Oriented x sd [y] ∧
  y.inner.map (Loc.eval τ) = stop.saved.rows.items.map SiteInput.p ∧
  y.polarity = j.z.polarity ∧ (y.owner = none ∧ ∀ V K, Stamp.Guards τ S V K y) ∧ Exchange s t j.z y w

def Fork (s t : State) (j : Job S T H) (w : Word) (g : Heap) (n i : ℕ)
    (l r : ColumnRay.Shot) :=
  ∃ u, saved u = saved (Phase.ready s w) ∧ saved t = saved u ∧
    Branch j.z u t g (i+1) l r ∧
    sliceLen t.heap (true,l.site) + sliceLen t.heap (false,r.site) = n ∧
    ∃ p q a d, s.heap.lookup j.z.addr = some (siteRow j.z p q a d w) ∧
      Split (s.heap.insert j.z.addr (siteRow j.z p q a d)) j.z.storage g

variable {p b l r : Word} {lane : List Loc}

theorem nil_storage (frame : Access.Frame u lane j.z p b l r w g)
    (nil : j.z.handle = .nil) : j.z.entries = [] ∧ j.z.storage = ∅ := by
  have rep := frame.tree
  split at rep
  · obtain ⟨_,tree⟩ := rep
    rcases tree with ⟨_,e,_,h⟩|⟨_,_,_,_,⟨_,ptr,_⟩,_⟩
    · exact ⟨e,h⟩
    rw [nil] at ptr
    contradiction
  obtain ⟨_,tree,_⟩ := rep
  have eq := (SplitterFast.root_nil tree).1.mp nil
  exact ⟨eq,(SplitterFast.root_nil tree).2 eq⟩

theorem emptyPause_runs (frame : Access.Frame u lane j.z p b l r w g)
    (nil : j.z.handle = .nil) :
    let y := suspend j.z .nil 0 ∅
    ∃ t, emptyPause.Runs u t 39 u.size ∧
      saved t = Function.update (saved u) (arg 3) (.ptr j.z.addr) ∧
      t.reg (port 0) = w ∧ Split t.heap ∅ (Archive.clean g y (saved u (arg 2)) (saved u (arg 3))) := by
  intro y
  let a := u.put (port 0) .nil
  have hp : a.heap = g := by
    change u.heap = g
    rw [frame.split.eq,(nil_storage frame nil).2,Finmap.empty_union]
  have bank : saved a = saved u := by funext i;exact Function.update_of_ne (apart _ _) ..
  obtain ⟨v,step,keep,hv,_⟩ := Archive.pause_runs (s:=a) (by rw [bank];exact frame.cur)
    (by rw [hp];exact frame.detached) (by rw [bank];exact frame.closed) 0 ∅
  rw [bank] at keep
  obtain ⟨t,last,heap,_,push⟩ := saveHeader_runs (s:=v) (by rw [keep];exact frame.cur)
  rw [keep] at push
  let out := t.put (port 0) (t.reg (slot (arg 8)))
  have run := Routine.seq_runs (port 27) (rClear_runs u (port 0)) (Routine.seq_runs (port 27) step
    (Routine.seq_runs (port 27) last (rCopy_runs t (slot (arg 8)) (port 0))))
  have le : v.size ≤ u.size := step.output_size
  refine ⟨out,run.mono le_rfl (by have := last.output_size;change max u.size (max u.size _) ≤ _;omega),?_,?_,?_,fun _ m _ => Finmap.notMem_empty m⟩
  · rw [←push];funext i;exact Function.update_of_ne (apart _ _) ..
  · have goal : saved t (arg 8) = w := by
      rw [push,Function.update_of_ne (by decide : arg 8 ≠ arg 3),frame.tail]
    simpa only [out,Store.put,Function.update_self,Fusion.reg_saved] using goal
  change t.heap = _
  rw [heap,hv,hp,bank,Finmap.empty_union,show a.reg (port 0) = .nil by simp [a,Store.put]]

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
