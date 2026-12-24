module
public import DCH.Unified.Merger.SpineCore.PinHeap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}

abbrev Machine := Store 35 10
abbrev Program := Routine 35 10
abbrev Op := Step 35 10

structure Cursor (s : Machine) (a b head_ : Word) (vs : List Loc) (zs : List SiteData) : Prop where
  tape : s.reg 16 = a
  root : s.reg 17 = b
  lane : s.reg 18 = Ends.first vs
  site : s.reg 19 = ptr zs
  nil : s.reg 20 = .nil
  head : s.reg 21 = head_

def prepare (high : Bool) : Op := .seq (.read 18 2 0) (.read 19 (if high then 3 else 2) 13)
def test (high : Bool) : Program := .seq 20 ((prepare high).toRoutine 20) ((check high).bank 19)

variable {s : Machine} {a b head_ : Word}

theorem test_runs (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (st : State x g h) (sp : Split s.heap h f) (mv : v ∈ x.all) (mz : z ∈ spine x)
    (cur : Cursor s a b head_ (v::vs) (z::zs)) (high : Bool) :
    ∃ y, (test high).Runs s y (3 + 1 + cost high) s.size ∧ y.heap = s.heap ∧
      Cursor y a b head_ (v::vs) (z::zs) ∧
      y.reg 14 = Shadow.bit (decide (column c high z ≤ (v.eval τ).1)) := by
  obtain ⟨_,_,lk,cache,_⟩ := live.graph.baseRows mv
  have rd := sp.read (Extract.loc_read_mask live st.toMask mv
    (live.placed.loc _ (List.mem_toFinset.mpr mv) _ lk))
  obtain ⟨_,hit,lo,hi⟩ := site live st.toMask mz
  have vp : s.reg 18 = .ptr v.addr := cur.lane
  have zp : s.reg 19 = .ptr z.addr := cur.site
  let u := (s.put 0 (.ptr v.cache)).put 13 (.ptr (edge high z).addr)
  have ev : (prepare high).exec s = some u := by
    cases high
    · simp +decide [prepare,Step.exec,Store.put,vp,zp,rd,sp.read hit,u,edge,lo,DisjointCore.pinned,cache]
    simp +decide [prepare,Step.exec,Store.put,vp,zp,rd,sp.read hit,u,edge,hi,DisjointCore.pinned,cache]
  have pre : ((prepare high).toRoutine 20).Runs s u 3 s.size := (Step.sound _ _ ev).1
  obtain ⟨t,go,eq,val⟩ := sv.test v mv z mz high (u.base (R:=16) (K:=19)) _ _
    st.toMask sp rfl rfl
  have run := (check high).bank_runs (u.extra (R:=16) (K:=19)) go
  rw [Store.extend_base] at run
  let y := t.extend (u.extra (R:=16) (K:=19))
  have save (i : Fin 19) : y.reg (Fin.natAdd 16 i) = u.reg (Fin.natAdd 16 i) := by
    simp [y,Store.extend,Store.extra]
  have out : y.reg 14 = t.reg 14 := by
    change (y.base (R:=16) (K:=19)).reg 14 = _
    rw [show y.base (R:=16) (K:=19) = t from Store.base_extend ..]
  refine ⟨y,(Routine.seq_runs 20 pre run).mono le_rfl (max_le le_rfl le_rfl),eq,
    ⟨(save 0).trans cur.tape,(save 1).trans cur.root,(save 2).trans cur.lane,
      (save 3).trans cur.site,(save 4).trans cur.nil,(save 5).trans cur.head⟩,out.trans val⟩

end Pin

end DCH.Unified.Merger.SpineCore.Init
