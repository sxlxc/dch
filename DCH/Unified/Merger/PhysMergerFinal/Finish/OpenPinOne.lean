module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServicePair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOverlay
import Mathlib.Tactic

/-! The additional sites are detached by testing precisely their old header pointers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace OpenPin
open PinUndo PinCourse DisjointCoreBack.Hull GraphRows
open FingerTree24Mut (Step)
abbrev Bank := Store 128 10
abbrev Signals := Fin 128 → Word
abbrev Inst := Step 128 10
abbrev Routine128 := Routine 128 10

variable {x : Data} {h g k u f : Heap} {v : Loc} {vs : List Loc}
  {i : ℕ} {row : Row} {east : Bool} {m : Bank} {a b p : Word}

def erase (a b : Word) (r : Row) := if r 8 = a ∨ r 8 = b then Function.update r 8 .nil else r

def next (v : Loc) (a b : Word) (h : Heap) :=
  match h.lookup v.cache with
  | none => h
  | some r => h.insert v.cache (erase a b r)

def first (east : Bool) : Fin 128 := if east then 6 else 9
def second (east : Bool) : Fin 128 := if east then 7 else 4

def visit (east : Bool) : Inst :=
  .seq (.read 1 2 10) (.seq (PinUndo.step (W:=112) east)
    (.seq (.read 10 8 11) (.ifEq 11 (first east) (.write 10 8 0)
      (.ifEq 11 (second east) (.write 10 8 0) .skip))))

def SteadyRegs (s t : Signals) :=
  ∀ i, i ∉ ([1,2,3,10,11] : List (Fin 128)) → t i = s i

theorem next_at (lk : h.lookup v.cache = some row) :
    next v a b h = h.insert v.cache (erase a b row) := by rw [next,lk]

theorem next_frame (sp : Split u h f) (lk : h.lookup v.cache = some row) :
    Split (next v a b u) (next v a b h) f := by
  rw [next_at lk,next_at (sp.read lk)]
  exact sp.insert (sp.sep _ (Finmap.mem_of_lookup_eq_some lk)) _

theorem next_keys (lk : h.lookup v.cache = some row) :
    (next v a b h).keys = h.keys := by
  rw [next_at lk,keys_insert_eq,Finset.insert_eq_of_mem
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))]

theorem next_pins (lk : h.lookup v.cache = some row) (mv : v.cache ∈ x.all.map Loc.cache) :
    PinsOnly x h (next v a b h) := by
  refine ⟨next_keys lk,?_,?_⟩
  · intro i r rd
    rw [next_at lk] at rd
    by_cases eq : i = v.cache
    · subst i
      have same : erase a b row = r := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd)
      subst r
      refine ⟨_,lk,fun j ne => ?_⟩
      simp only [erase]
      split
      · exact (Function.update_of_ne ne ..).symm
      rfl
    exact ⟨_,(Finmap.lookup_insert_of_ne _ eq).symm.trans rd,fun _ _ => rfl⟩
  intro i ne
  rw [next_at lk]
  exact Finmap.lookup_insert_of_ne _ fun e => ne (e.symm ▸ mv)

theorem visit_runs (nil : m.reg 0 = .nil) (cur : m.reg 1 = .ptr v.addr)
    (left : m.reg (first east) = a) (right : m.reg (second east) = b)
    (read : Field m.heap v.addr 2 (.ptr v.cache))
    (move : Advance m.heap east v p) (live : m.heap.lookup v.cache = some row) :
    ∃ t, (visit east).exec m = some t ∧ t.heap = next v a b m.heap ∧
      t.reg 1 = p ∧ SteadyRegs m.reg t.reg := by
  let s := m.put 10 (.ptr v.cache)
  obtain ⟨n,run,held,out⟩ := step_exec (m:=s) (W:=112)
    (show s.reg 0 = .nil by simp [s,Store.put,nil]) (v:=v)
    (show s.reg 1 = .ptr v.addr by simp [s,Store.put,cur]) move
  let w := n.put 11 (row 8)
  have steady : SteadyRegs m.reg w.reg := by
    intro i ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    exact (Function.update_of_ne ne.2.2.2.2 ..).trans
      ((held.2 i ne.1 ne.2.1 ne.2.2.1).trans (Function.update_of_ne ne.2.2.2.1 ..))
  have addr : n.reg 10 = .ptr v.cache :=
    (held.2 _ (by decide) (by decide) (by decide)).trans (by simp [s,Store.put])
  have front : w.reg (first east) = a :=
    (steady _ (by cases east <;> decide)).trans left
  have back : w.reg (second east) = b :=
    (steady _ (by cases east <;> decide)).trans right
  have test : w.reg 11 = row 8 := by simp [w,Store.put]
  have da : w.reg 10 = .ptr v.cache := by simpa [w,Store.put] using addr
  have zero := (steady 0 (by decide)).trans nil
  have same : n.heap = m.heap := held.1
  have base : w.heap = m.heap := same
  obtain ⟨r,lk,eq⟩ := read
  refine ⟨{w with heap := next v a b m.heap},?_,rfl,
    by simpa [w,Store.put] using out,steady⟩
  have pre : (Step.read 1 2 10 : Inst).exec m = some s := by simp [Step.exec,cur,lk,eq,s]
  have mid : (Step.read 10 8 11 : Inst).exec n = some w := by simp [Step.exec,addr,same,live,w]
  rw [visit,Step.exec,pre,Option.bind_some,Step.exec,run,Option.bind_some,Step.exec,mid,Option.bind_some]
  rw [next_at live]
  by_cases l : row 8 = a
  · simp [Step.exec,front,test,l,da,zero,base,live,erase]
  by_cases r' : row 8 = b
  · simp [Step.exec,front,back,test,r',da,zero,base,live,erase]
  have eq' : m.heap.insert v.cache row = m.heap := by
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = v.cache
    · subst i
      exact (Finmap.lookup_insert _).trans live.symm
    exact Finmap.lookup_insert_of_ne _ e
  simp only [erase,ite_eq_right (not_or.mpr ⟨l,r'⟩),eq']
  simp [Step.exec,front,back,test,l,r',←base]

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
