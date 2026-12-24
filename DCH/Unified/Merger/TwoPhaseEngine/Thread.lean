module
public import DCH.Unified.Merger.TwoPhaseEngine.Spine
public import DCH.Unified.Merger.SpineCore.ThreadLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open SpineCore.Init DCH.Unified.JoinDelete
variable {S T : Finset Point} {H L : Finset Shortcut}
  {other : CandidateTable T} {bands : List (SiteBand S T H)}
  {op : Opposite (K:=L) other bands} {sta edit : List SiteData}
  {rows : List (Bool × SiteData)} {d : Bool}

def switch (d : Bool) (z : SiteData) := if z.hi.kind = .equality then !d else d

/-- The next archive is selected by the kind of the high bound.
The active side after the final cell is immaterial. -/
inductive Follows : Bool → List (Bool × SiteData) → Prop
  | done (d : Bool) : Follows d []
  | step {d : Bool} {z : SiteData} {rest : List (Bool × SiteData)} (free : z.owner = none)
      (tail : Follows (switch d z) rest) :
      Follows d ((d,z)::rest)

theorem Follows.scan (steps : Follows d rows) :
    SpineCore.Init.Scan (stream d rows) (stream (!d) rows) (rows.map Prod.snd) := by
  induction steps with
  | done => exact .stop
  | @step d z rest free _ ih =>
    have west : stream d ((d,z)::rest) = z :: stream d rest := by simp [stream]
    have east : stream (!d) ((d,z)::rest) = stream (!d) rest := by simp [stream]
    rw [west,east,List.map_cons]
    apply SpineCore.Init.Scan.take free
    by_cases h : z.hi.kind = .equality <;> simpa [SpineCore.Init.turn,switch,h] using ih

def pick (d : Bool) (sta edit : List SiteData) := if d then edit else sta

theorem Weaves.thread (w : Weaves op sta edit rows) (steps : Follows d rows) :
    SpineCore.Init.Scan (pick d sta edit) (pick (!d) sta edit) (rows.map Prod.snd) := by
  rw [←w.2.1,←w.2.2]
  cases d <;> exact steps.scan

def changes (sta edit : List SiteData) : List SpineCore.Patch :=
  (sta ++ edit).map fun z => ⟨z.addr,7,8⟩

def Links (h : Heap) (rows : List SiteData) :=
  ∀ pre z post, rows = pre ++ z :: post → ∃ row, h.lookup z.addr = some row ∧
    row 7 = optPtr (pre.getLast?.map SiteData.addr) ∧ row 8 = optPtr (post.head?.map SiteData.addr)

def threadSpineRoutine : Machine := embed (SpineCore.Init.loop.bank 16)

theorem threadSpine_runs {g frame : Heap} {t : State} {tape root : Word}
    (w : Weaves op sta edit rows) (steps : Follows d rows)
    (nd : ((sta ++ edit).map SiteData.addr).Nodup)
    (l : Feed g (changes sta edit) sta) (r : Feed g (changes sta edit) edit)
    (sp : Split t.heap g frame)
    (a : At ((low t).base (R:=16) (K:=16)) none (pick d sta edit) (pick (!d) sta edit) tape root) :
    let n := 32*(sta.length+edit.length)+6
    ∃ y h, threadSpineRoutine.Runs t y n t.size ∧ Hardware.Audited threadSpineRoutine t y n t.size ∧
      Split y.heap h frame ∧ h.keys = g.keys ∧ SpineCore.Mask g h (changes sta edit) ∧
      Links h (rows.map Prod.snd) ∧ (∀ i ∉ (sta++edit).map SiteData.addr, h.lookup i = g.lookup i) ∧
      saved y = saved t := by
  have feed (b) : Feed g (changes sta edit) (pick b sta edit) := by cases b;exact l;exact r
  obtain ⟨u,go,part,mask,_⟩ := SpineCore.Init.loop_runs (w.thread steps) (feed _) (feed _)
    (blank g _) (s:=(low t).base (R:=16) (K:=16)) sp (by simp [Site]) a
  have len : (pick d sta edit).length + (pick (!d) sta edit).length =
      sta.length + edit.length := by cases d;exact rfl;exact Nat.add_comm ..
  rw [len] at go
  have lift := SpineCore.Init.loop.bank_runs ((low t).extra (R:=16) (K:=16)) go
  rw [Store.extend_base] at lift
  obtain ⟨y,run,out,bank⟩ := embed_runs (s:=t) lift
  have hp : y.heap = u.heap := congrArg Store.heap out
  have mem {zs} (q : Feed g (changes sta edit) zs) : ∀ z ∈ zs, z.addr ∈ g.keys := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨_,lk⟩ := q.1.row
      exact List.forall_mem_cons.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),ih q.2⟩
  refine ⟨y,_,run,Hardware.audited run,hp.symm ▸ part,mask.keys,mask,?_,?_,bank⟩
  · intro pre z post eq
    have live : ∀ z ∈ rows.map Prod.snd, z.addr ∈ g.keys := fun z m =>
      (List.mem_append.mp (w.perm.subset m)).elim (mem l z) (mem r z)
    simpa [ptr,front] using stitch_links none ((w.perm.map _).nodup_iff.mpr nd) live pre z post eq
  exact fun _ m => stitch_off (fun hit => m ((w.perm.map _).subset hit)) (by simp)

end DCH.Unified.Merger.TwoPhaseEngine
