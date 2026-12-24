module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanMarked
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

open Contact
open DisjointCoreTwoPhase.Crossing (patch replace)
variable {u : State} {p d : ColumnRay.Shot} {back : Bool} {z : Crossing.Contact}
  {e : EdgeEquality S T H} {a : BoundRec}

def setBound (back : Bool) : Machine :=
  .seq (port 27) (rCopy (slot (if back then arg 5 else anchor)) (port 0))
    ((patch back).toRoutine (port 27))

structure Patched (h : Heap) (p : ColumnRay.Shot) (back : Bool)
    (z : Crossing.Contact) (τ : Params) (e : EdgeEquality S T H) : Prop where
  bound : h.lookup (p.bound back).addr = some (boundRow (z.bound (p.bound back)))
  line : h.lookup p.line.addr = some (lineRow z.line)
  header : h.lookup p.site.addr = some (p.header p.l p.r)
  old : z.old = p.line
  valid : (boundary (z.finish p.site back) back).matches τ back (.equality e)

theorem setBound_runs (mark : Marked s.heap p back)
    (pos : saved s (if back then arg 5 else anchor) = .ptr p.site.addr)
    (cursor : saved s (Emit.source 2) = .ptr z.query.sep)
    (data : PatchRows s.heap (p.bound back) z back) (old : z.old = p.line)
    (geom : Crossing.Geometry z back τ e) :
    ∃ t, (setBound back).Runs s t 35 s.size ∧ saved t = saved s ∧
      Changes (p.cells back) s.heap t.heap ∧ Patched t.heap p back z τ e := by
  let v := s.put (port 0) (.ptr p.site.addr)
  have cp := rCopy_runs s (slot (if back then arg 5 else anchor)) (port 0)
  change s.reg (slot _) = _ at pos
  rw [pos] at cp
  have sv : saved v = saved s := by
    funext i;simp [Fusion.reg_saved,v,Store.put,apart]
  obtain ⟨t,run,bank,hp⟩ := Contact.patch_runs (s:=v) (z:=p.site)
    (back:=back) (c:=z) (by simp [Fusion.reg_low,v,Store.put]) mark.head (by rw [sv,cursor]) data
  change t.heap = replace s.heap (p.bound back) z at hp
  refine ⟨_,(Routine.seq_runs _ cp run).mono le_rfl (max_le le_rfl le_rfl),bank.trans sv,?_,
    ⟨?_,?_,?_,old,geom.matches⟩⟩
  · obtain ⟨_,edge,_⟩ := data.edge
    rw [hp]
    exact .write (.write .refl (by simp [Shot.cells,old]) (Finmap.mem_of_lookup_eq_some edge) _)
      (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some mark.bound) _
  · rw [hp,replace,Finmap.lookup_insert]
  · rw [hp,replace,Finmap.lookup_insert_of_ne _ mark.diff.symm,old,Finmap.lookup_insert]

  rw [hp,replace,old,Finmap.lookup_insert_of_ne _ mark.separate.1,
    Finmap.lookup_insert_of_ne _ mark.separate.2,mark.head]

theorem Patched.keep (out : Patched h p back z τ e)
    (change : Changes (d.cells (!back)) h g)
    (sep : (p.cells back).Disjoint (d.cells (!back))) : Patched g p back z τ e :=
  ⟨(change.read (sep (a:=(p.bound back).addr) (by simp [Shot.cells]))).trans out.bound,
   (change.read (sep (a:=p.line.addr) (by simp [Shot.cells]))).trans out.line,
   (change.read (sep (a:=p.site.addr) (by simp [Shot.cells]))).trans out.header,out.old,out.valid⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
