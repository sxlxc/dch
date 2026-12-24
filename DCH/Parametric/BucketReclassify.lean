module

public import DCH.Parametric.BucketArchive
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! One physical split relocation determines a canonical destination from
the recorded separator, then patches both canonical and settled links. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native.Historical
open PointerMachine HeapFrame Incidence
open Sentinels.Symbolic.RecordKeys
open NavigationRoute (port)
open PageKeyMachine (Width)
open Registry.Native (Directory)
open scoped Classical

def embedding (n : ℕ) (fit : n≤47) : Fin n ↪ Fin (Width+47) := (Fin.castLEEmb fit).trans (Fin.natAddEmb Width)
def lift {n : ℕ} (p : Routine n 6) (fit : n≤47) := RegisterMap.program p (embedding n fit)
def gather {n : ℕ} (fit : n≤47) (s : Mem) := RegisterMap.gather (embedding n fit) s
def returned {n : ℕ} (fit : n≤47) (s : Mem) (t : PointerMachine.Store n 6) := RegisterMap.store (embedding n fit) s.reg t

theorem lift_runs {n : ℕ} (p : Routine n 6) {fit : n≤47} (s : Mem) {t k peak}
    (run : p.Runs (gather fit s) t k peak) : (lift p fit).Runs s (returned fit s t) k peak := by
  have call := RegisterMap.runs p (embedding n fit) s.reg run
  simpa only [gather,RegisterMap.store_gather,lift,returned] using call

theorem returned_out {n : ℕ} (fit : n≤47) (s : Mem) (t : PointerMachine.Store n 6) (j : Fin 47) (high : n≤j.val) :
    (returned fit s t).reg (port j)=s.reg (port j) := by
  apply RegisterMap.outside
  intro k eq
  have e := congrArg Fin.val eq
  change Width+k.val=Width+j.val at e;omega

theorem returned_in {n : ℕ} (fit : n≤47) (s : Mem) (t : PointerMachine.Store n 6) (i : Fin n) :
    (returned fit s t).reg (embedding n fit i)=t.reg i := RegisterMap.inside ..

def reclassify : Routine (Width+47) 6 := .seq (port 46) classify (lift (Registry.Native.edit .canonical) (by decide))

theorem reclassify_runs (s : Mem) {c e links page fb tag bounds i event a}
    (registry : Registry.Native.At c e s.heap links) (closed : Registry.Native.Closed c links)
    (fallback : fb.Valid tag) (line : Ref.line i∈c.nodes.live) (ends_ : Endpoints c e fb tag s.heap bounds i)
    (atEvent : EventAt c page fb tag s.heap event a) (ptr : s.reg (port 0)=.ptr (c.nodes.address (.line i)))
    (ep : s.reg (port 20)=.ptr a) :
    let j := (event.dest (bounds i).1 (bounds i).2).ret
    ∃t,reclassify.Runs s t (2*NavigationCompare.clock+170) s.size ∧
      LinksChange c e s.heap t.heap (Registry.edit .canonical links i (some j)).ret ∧
      ∀r : Fin 47,14≤r.val → t.reg (port r)=s.reg (port r) := by
  obtain ⟨m,choose,mh,dest,room,same⟩ := classify_runs s registry fallback line ends_ atEvent ptr ep
  let j := (event.dest (bounds i).1 (bounds i).2).ret
  let fit : 14≤47 := by decide
  have good : Registry.Native.Room c (some j) := by intro r eq;cases Option.some.inj eq;exact room
  obtain ⟨v,run,new_,keys,rows,_⟩ := Registry.Native.edit_runs (s:=gather fit m) .canonical (mh ▸ registry) line (some j) good
    ((same 0 (by decide)).trans ptr) dest
  have full := Routine.seq_runs (port 46) choose (lift_runs _ m run)
  have sz : m.size=s.size := congrArg (fun h => h.keys.card) mh
  refine ⟨_,full.mono (by omega) (by change max s.size m.size≤_;omega),
    ⟨new_,closed.edit registry .canonical line _ good,keys.trans (congrArg Finmap.keys mh),
      fun i hi => (rows _ hi).trans (congrArg (fun h => h.lookup i) mh)⟩,?_⟩
  intro r hr;rw [returned_out fit m v r hr]
  apply same
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

end DCH.IntervalTree.BucketMemory.Native.Historical
