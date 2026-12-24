module

public import DCH.Parametric.BucketReclassify
import Mathlib.Tactic

/-! Reclassify a complete saved canonical list against a single physical
split event. Exact symbolic comparisons and two incidence edits per line
cost a fixed number of instructions independent of the epoch size. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native.Historical
open PointerMachine HeapFrame Incidence Parametric Merger.Physical.BridgeCode
open Sentinels.Symbolic.RecordKeys
open NavigationRoute (port)
open PageKeyMachine (Width)
open Registry.Native (Directory Entry names front Cells)
open scoped Classical

def lower (s : Mem) := gather (n:=43) (by decide) s
def fetch := lift (Walk.fetch.code 42) (by decide)
def mark := lift (ResidentCommands.mark.code 42) (by decide)
def init := lift (ResidentCommands.init.code 42) (by decide)
def body := Routine.seq (port 42) fetch (.seq (port 42) reclassify mark)
def testCursor := Comparison.equal (port 41) (port 42)
def loop := Routine.repeatWhile testCursor (port 42) body
def program := Routine.seq (port 42) init loop
def unit (N : ℕ) := 2*N+180

set_option maxRecDepth 5000 in
theorem body_runs {N : ℕ} (limit : NavigationCompare.clock=N) (s : Mem) {c e links page fb tag bounds i event a x xs} (registry : Registry.Native.At c e s.heap links)
    (closed : Registry.Native.Closed c links) (fallback : fb.Valid tag) (live : Ref.line i∈c.nodes.live)
    (ends_ : Endpoints c e fb tag s.heap bounds i) (event_ : EventAt c page fb tag s.heap event a)
    (ep : s.reg (port 20)=.ptr a) (cells : Cells c s.heap (x::xs)) (ready : Walk.ready (lower s) (x::xs)) (site : x.site=.line i) :
    ∃t,body.Runs s t (unit N-2) s.size ∧
      LinksChange c e s.heap t.heap (Registry.edit .canonical links i (some (event.dest (bounds i).1 (bounds i).2).ret)).ret ∧
      Walk.ready (lower t) xs ∧ t.reg (port 20)=s.reg (port 20) ∧ t.reg (port 44)=s.reg (port 44) := by
  let lo := lower s
  let opened := Walk.opened lo c x xs
  have cell : Cells c lo.heap (x::xs) := cells
  have atCursor : lo.reg 39=front (x::xs) := ready.1
  have rd : Walk.fetch.exec lo=some opened := by simp [Walk.fetch,Walk.opened,ops,Script.exec,Atom.exec,atCursor,front,cell.1,Registry.Native.packetRow,Store.put,opened]
  let b := returned (by decide : 43≤47) s opened
  have first := lift_runs (Walk.fetch.code 42) s (fit:=by decide) (Walk.fetch.sound 42 rd).1
  have held (j : Fin 43) := returned_in (by decide : 43≤47) s opened j
  have arg : b.reg (port 0)=.ptr (c.nodes.address (.line i)) := (held 0).trans (by simp [opened,Walk.opened,Store.put,site])
  have eventPtr : b.reg (port 20)=s.reg (port 20) := (held 20).trans rfl
  obtain ⟨z,call,change_,keep⟩ := reclassify_runs b registry closed fallback live ends_ event_ arg (eventPtr.trans ep)
  rw [limit] at call
  have zero : (lower z).reg 42=.nil := (keep 42 (by decide)).trans ((held 42).trans ready.2.1)
  have cursor : z.reg (port 39)=front xs := (keep 39 (by decide)).trans ((held 39).trans rfl)
  let out := ResidentCommands.marked (lower z)
  let t := returned (by decide : 43≤47) z out
  have last := lift_runs (ResidentCommands.mark.code 42) z (fit:=by decide) (ResidentCommands.mark.sound 42 (ResidentCommands.mark_exec (lower z) zero)).1
  have final_ (j : Fin 43) := returned_in (by decide : 43≤47) z out j
  have full := Routine.seq_runs (port 42) first (Routine.seq_runs (port 42) call last)
  have sz : z.size=s.size := congrArg Finset.card change_.keys
  refine ⟨t,full.mono (by change 4+1+((2*N+170)+1+2)≤2*N+180-2;omega)
    (by change max s.size (max s.size z.size)≤_;omega),change_,?_,(final_ 20).trans ((keep 20 (by decide)).trans eventPtr),?_⟩
  · exact ⟨(final_ 39).trans cursor,(final_ 42).trans zero,(final_ 41).trans (congrArg ResidentCommands.marker cursor)⟩
  · exact (returned_out (by decide : 43≤47) z out 44 (by decide)).trans ((keep 44 (by decide)).trans (returned_out (by decide : 43≤47) s opened 44 (by decide)))

set_option maxRecDepth 5000 in
theorem loop_runs {N : ℕ} (limit : NavigationCompare.clock=N) (s : Mem) {c e links page fb tag bounds event a} (entries : List Entry) (ids : List ℕ)
    (registry : Registry.Native.At c e s.heap links) (closed : Registry.Native.Closed c links)
    (fallback : fb.Valid tag) (ends_ : ∀i∈ids,Ref.line i∈c.nodes.live ∧ Endpoints c e fb tag (archive c s.heap) bounds i)
    (event_ : EventAt c page fb tag (archive c s.heap) event a) (ep : s.reg (port 20)=.ptr a)
    (cells : Cells c s.heap entries) (ready : Walk.ready (lower s) entries) (order : entries.map Entry.site=ids.map Ref.line)
    (free : Disjoint (names entries) c.areaAll) :
    ∃t,loop.Runs s t (unit N*ids.length+1) s.size ∧ LinksChange c e s.heap t.heap (setHomes bounds event links ids).ret.data ∧ t.reg (port 20)=s.reg (port 20) ∧ t.reg (port 44)=s.reg (port 44) := by
  induction entries generalizing s links ids with
  | nil =>
    cases ids with
    | nil => exact ⟨s,(Routine.while_done (test:=testCursor) (reg:=port 42) (body:=body) (s:=s) (show testCursor.target s=some false from Walk.test_nil ready)).mono (by simp) le_rfl,⟨registry,closed,rfl,fun _ _ => rfl⟩,rfl,rfl⟩
    | cons => simp at order
  | cons x xs ih =>
    cases ids with
    | nil => simp at order
    | cons i is_ =>
      obtain ⟨label,tail⟩ := List.cons.inj order
      obtain ⟨hi,k⟩ := ends_ i List.mem_cons_self
      obtain ⟨b,one,changed,next_,arg,save⟩ := body_runs limit s registry closed fallback hi (k.mono (archive_kept c s.heap)) (event_.mono (archive_kept c s.heap)) ep cells ready label
      have same := archive_eq changed.same
      have reads := cells.2.mono (fun j hj => changed.same _ (Finset.disjoint_left.mp free (show j∈names (x::xs) by simpa [Registry.Native.names] using Or.inr (a:=j=x.address) hj)))
      have small : names xs⊆names (x::xs) := by simp [Registry.Native.names]
      obtain ⟨t,rest,out,eventPtr,saved⟩ := ih b is_ changed.registry changed.closed (fun j hj => same ▸ ends_ j (.tail _ hj))
        (same ▸ event_) (arg.trans ep) reads next_ tail (free.mono_left small)
      have full := Routine.while_step (test:=testCursor) (show testCursor.target s=some true from Walk.test_cons ready) one rest
      have sz : b.size=s.size := congrArg Finset.card changed.keys
      refine ⟨t,full.mono (by simp only [List.length_cons,Nat.mul_add,Nat.mul_one,unit];omega) (by rw [sz];simp),
        ⟨out.registry,out.closed,out.keys.trans changed.keys,fun j hj => (out.same _ hj).trans (changed.same _ hj)⟩,eventPtr.trans arg,saved.trans save⟩

end DCH.IntervalTree.BucketMemory.Native.Historical
