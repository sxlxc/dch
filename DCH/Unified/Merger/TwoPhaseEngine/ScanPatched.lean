module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanNormal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u v out : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap} {e f : EdgeEquality S T H} {z z' : Crossing.Contact}
  {events : List GuardWindowBridge.Schedule.Event}
variable {xs : List ℕ} {k : ℕ}
open GuardWindowBridge Schedule
variable {back : Bool}

theorem Patched.boundRead (patch : Patched y.heap p back z τ e)
    (keep : Seed.Contains y.heap out.heap) :
    ReadBound x sd h out.heap (z.bound (p.bound back)) := by
  refine ⟨?_,by intro eq;contradiction,?_,by intro eq;contradiction⟩
  · intro line m
    have eq : z.line.addr = p.line.addr := by simp [Crossing.Contact.line,patch.old]
    obtain rfl := Option.mem_some_iff.mp (show line ∈ some z.line from m)
    rw [eq]
    exact keep _ _ patch.line
  simp [facingLine,Crossing.Contact.bound]

theorem Patched.tree (patch : Patched y.heap p back z τ e)
    (keep : Seed.Contains y.heap out.heap) (op : OpenHandle out.heap p) :
    let cell := z.finish p.site back
    (Seed.Contains cell.storage out.heap ∧ TreeAt cell p.p p.q) ∧
    ∃ a b, out.heap.lookup cell.addr = some (siteRow cell p.p p.q a b p.work) := by
  obtain ⟨closed,sub,tree⟩ := op
  have ok : TreeAt p.site p.p p.q := by rw [TreeAt,ite_eq_right (by simp [closed])];exact tree
  have hdr := keep _ _ patch.header
  cases back <;> exact ⟨⟨sub,ok⟩,_,_,hdr⟩

theorem Deleted.handles (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) [] bottom)
    (hp : b.heap = flagged l r t.heap) (inc : Seed.Contains u.heap v.heap)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap)
    (keep : Seed.Contains y.heap out.heap) :
    OpenHandle out.heap p ∧ OpenHandle out.heap d ∧
      ∀ k ∈ descriptors j.z, out.heap.lookup k = s.heap.lookup k := by
  have fresh := (List.nodup_append.mp (cut.region fork layout hp).unique).1
  rw [freshRows,List.append_assoc (p.cells true ++ d.cells false)] at fresh
  have sep := (List.nodup_append.mp fresh).2.2
  have same (k) (m : k ∈ p.site.storage.keys.toList ++ d.site.storage.keys.toList)
      (row) (rd : u.heap.lookup k = some row) : out.heap.lookup k = some row := by
    have off : k ∉ p.cells true ++ d.cells false := fun bad => sep _ bad _ m rfl
    obtain ⟨a,b⟩ := not_or.mp (mt List.mem_append.mpr off)
    exact keep _ _ ((west.read a).trans ((east.read b).trans (inc _ _ rd)))
  obtain ⟨⟨⟨ol,cl,tl⟩,_⟩,⟨⟨or_,cr,tr⟩,_⟩,_⟩ := cut.installed
  refine ⟨⟨ol,?_,tl⟩,⟨or_,?_,tr⟩,?_⟩
  · exact fun k _ rd => same _ (by simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some rd]) _ (cl k _ rd)
  · exact fun k _ rd => same _ (by simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some rd]) _ (cr k _ rd)
  have core := (cut.after fork layout hp inc east west).1
  obtain ⟨⟨_,part,keys⟩,nd,_⟩ := layout
  obtain ⟨_,_,_,_,_,_,_,_,_,hdr,sp⟩ := fork
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at old
  obtain ⟨reg,eq⟩ := old.parent hdr sp
  intro k m
  have mem := List.mem_append_left ((js.map Job.z ++ []).flatMap SiteData.ids) m
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((reg.domain k).mpr (.inl mem))
  exact (keep _ _ (core _ _ rd)).trans (rd.symm.trans (eq _ mem))

end DCH.Unified.Merger.TwoPhaseEngine.Refine
