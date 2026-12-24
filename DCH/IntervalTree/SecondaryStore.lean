module

public import DCH.IntervalTree.Resident
public import DCH.Columns.Dictionary
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! A resident secondary has an enumerable point registry, a current
population counter, and a historical insertion counter. On an erasure
which crosses half density it rebuilds from the surviving registry.
The local rebuild has no deletion cost in the supplied heap. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Envelope Parametric Rebuild
open RBTree RBNode
open scoped Classical
namespace SecondaryStore

variable {H : Type} {D : ℕ → ℕ}

/-- In-order traversal of a dictionary, emitting points directly into the
shared tail. -/
def collect : Columns.Dictionary.Store → List Point → TimeM ℕ (List Point)
  | .nil,tail => ⟨tail,1⟩
  | .node _ l k r,tail =>
    let back := collect r tail
    let front := collect l (ofLex k :: back.ret)
    ⟨front.ret,front.time+back.time+1⟩

theorem collect_spec (t : Columns.Dictionary.Store) (tail : List Point) :
    (collect t tail).ret = t.toList.map ofLex ++ tail ∧ (collect t tail).time = 2*t.size+1 := by
  induction t generalizing tail with
  | nil => exact ⟨rfl,rfl⟩
  | node c l k r il ir =>
    have ⟨left,lt⟩ := il (ofLex k :: (collect r tail).ret)
    have ⟨right,rt⟩ := ir tail
    refine ⟨?_,?_⟩
    · change (collect l _).ret = _
      rw [left,right]; simp [RBNode.toList_node,List.append_assoc]
    · change (collect l _).time+(collect r tail).time+1 = _; rw [lt,rt]
      simp [RBNode.size]; omega

def load (hp : VerticalHeap H D) (s : H) : List Point → TimeM ℕ H
  | [] => ⟨s,1⟩
  | p::ps =>
    let step := hp.insert s p
    let out := load hp step.ret ps
    ⟨out.ret,step.time+out.time+1⟩

theorem load_ok (hp : VerticalHeap H D) (xs : List Point) {s B n} (v : hp.rep s B n)
    (nd : xs.Nodup) (fresh : ∀ p ∈ xs, p ∉ B) :
    let r := load hp s xs
    hp.rep r.ret (B ∪ xs.toFinset) (n+xs.length) ∧
      r.time+hp.potential r.ret ≤ hp.potential s+xs.length*(hp.factor*logBudget (n+xs.length)+1)+1 := by
  induction xs generalizing s n B with
  | nil => exact ⟨by simpa [load] using v,by simp [load,Nat.add_comm]⟩
  | cons p ps ih =>
    obtain ⟨nover,nodup⟩ := List.nodup_cons.mp nd
    obtain ⟨upd,price⟩ := hp.insert_ok v p (fresh p (by simp))
    have ⟨ret,work⟩ := ih upd nodup (by
      intro a ha; simp only [Finset.mem_insert,not_or]; exact ⟨fun e => nover (e ▸ ha),fresh a (by simp [ha])⟩)
    have tot : n+1+ps.length = n+(p::ps).length := by simp; omega
    rw [tot] at ret work
    refine ⟨by simpa [load,Finset.union_insert] using ret,?_⟩
    have bound := Nat.mul_le_mul_left hp.factor (logBudget_mono (show n+1 ≤ n+(p::ps).length by simp))
    change (hp.insert s p).time+(load hp (hp.insert s p).ret ps).time+1+hp.potential (load hp (hp.insert s p).ret ps).ret ≤ _
    rw [show (p::ps).length*(hp.factor*logBudget (n+(p::ps).length)+1) =
      ps.length*(hp.factor*logBudget (n+(p::ps).length)+1)+(hp.factor*logBudget (n+(p::ps).length)+1) from
      Nat.succ_mul ..]
    omega

structure State (H : Type) where
  heap : H
  members : Columns.Dictionary.Store
  epoch : Epoch

def State.Valid (hp : VerticalHeap H D) (s : State H) : Prop :=
  s.members.WF compare ∧ (Columns.Dictionary.contents s.members).card = s.epoch.live ∧
    hp.rep s.heap (Columns.Dictionary.contents s.members) s.epoch.history

def empty (hp : VerticalHeap H D) : State H := ⟨hp.empty,.nil,⟨0,0,le_rfl,le_rfl⟩⟩
theorem empty_ok (hp : VerticalHeap H D) : (empty hp).Valid hp := ⟨(∅ : RBSet Columns.Dictionary.Key compare).2,rfl,hp.empty_rep⟩

def credit (hp : VerticalHeap H D) (s : State H) := hp.potential s.heap+(2*hp.factor+10)*s.epoch.potential

def insert (hp : VerticalHeap H D) (s : State H) (p : Point) : TimeM ℕ (State H) :=
  let h := hp.insert s.heap p
  let dict := Columns.Tree.insert compare (toLex p) s.members
  ⟨⟨h.ret,dict.1,s.epoch.insert⟩,h.time+dict.2+2⟩

theorem insert_ok (hp : VerticalHeap H D) {s : State H} (vs : s.Valid hp) (p : Point)
    (fresh : p ∉ Columns.Dictionary.contents s.members) :
    let out := insert hp s p
    out.ret.Valid hp ∧ Columns.Dictionary.contents out.ret.members = Insert.insert p (Columns.Dictionary.contents s.members) ∧
    out.time+credit hp out.ret ≤ credit hp s + (6*hp.factor+25)*logBudget (s.epoch.live+1) := by
  obtain ⟨wf,count,rep⟩ := vs
  obtain ⟨newdict,change,cost⟩ := Columns.Dictionary.insert_correct s.members wf p
  obtain ⟨newheap,work⟩ := hp.insert_ok rep p fresh
  have pot := Rebuild.insert_credit s.epoch
  have card := Finset.card_insert_of_notMem fresh
  let dt := Columns.Tree.insert compare (toLex p) s.members
  change Columns.Dictionary.contents dt.1 = _ at change
  change dt.2 ≤ _ at cost
  refine ⟨⟨newdict,(congrArg Finset.card change).trans (card.trans (congrArg (· + 1) count)),change ▸ newheap⟩,change,?_⟩
  have c := s.epoch.density
  have hist := logBudget_twice (n := s.epoch.live) (m := s.epoch.history+1) (by omega)
  have grow := logBudget_mono (Nat.le_succ s.epoch.live)
  have dlog := (Nat.log_le_clog 2 (s.epoch.live+1))
  rw [count,Nat.log2_eq_log_two] at cost
  have pos : 1 ≤ logBudget (s.epoch.live+1) := Nat.le_add_right 1 _
  have a := Nat.mul_le_mul_left (2*hp.factor+10) pot
  have b := Nat.mul_le_mul_left hp.factor hist
  change (hp.insert s.heap p).time+dt.2+2+(hp.potential (hp.insert s.heap p).ret+(2*hp.factor+10)*s.epoch.insert.potential) ≤ _
  unfold credit
  have dictPrice : dt.2 ≤ 2*logBudget s.epoch.live := by unfold logBudget; omega
  nlinarith [Nat.mul_le_mul_left (2*hp.factor+10) grow,Nat.mul_le_mul_left hp.factor grow,
    Nat.mul_le_mul_left hp.factor pos]

/-- Enumerate the survivors and reinstall them in an empty heap when
the next successful deletion reaches the rebuilding threshold. -/
def erase (hp : VerticalHeap H D) (s : State H) (p : Point) : TimeM ℕ (State H) :=
  let dict := Columns.Tree.erase (compare (toLex p)) s.members
  if s.epoch.rebuildDue then
    let members := collect dict.1 []
    let next := load hp hp.empty members.ret
    ⟨⟨next.ret,dict.1,s.epoch.delete⟩,dict.2+members.time+next.time+hp.space s.heap+3⟩
  else
    let next := hp.delete s.heap p
    ⟨⟨next.ret,dict.1,s.epoch.delete⟩,dict.2+next.time+2⟩

private theorem enumeration (t : Columns.Dictionary.Store) (wf : t.WF compare) :
    let xs := (collect t []).ret
    xs.Nodup ∧ xs.toFinset = Columns.Dictionary.contents t ∧ xs.length = t.size := by
  have eq : (collect t []).ret = t.toList.map ofLex := by simpa using (collect_spec t []).1
  have nd : t.toList.Nodup := wf.out.1.toList_sorted.imp (fun {a b} h => (compare_lt_iff_lt.mp h.1).ne)
  refine ⟨eq ▸ List.Nodup.map ofLex.injective nd,?_,?_⟩
  · ext q; simp [eq,Columns.Dictionary.contents]
  · rw [eq,List.length_map,RBNode.size_eq]

theorem erase_ok (hp : VerticalHeap H D) {s : State H} (vs : s.Valid hp) (p : Point)
    (member : p ∈ Columns.Dictionary.contents s.members) :
    let out := erase hp s p
    out.ret.Valid hp ∧ Columns.Dictionary.contents out.ret.members = (Columns.Dictionary.contents s.members).erase p ∧
    out.time+credit hp out.ret ≤ credit hp s +
      (6*hp.factor+32)*logBudget s.epoch.live+hp.factor*(D s.epoch.history+1) := by
  obtain ⟨wf,count,rep⟩ := vs
  let dict := Columns.Tree.erase (compare (toLex p)) s.members
  have ⟨repD,updated,dtime⟩ := Columns.Dictionary.erase_correct s.members wf p
  change dict.1.WF compare at repD
  change Columns.Dictionary.contents dict.1 = _ at updated
  change dict.2 ≤ _ at dtime
  have pos : 0 < s.epoch.live := count ▸ Finset.card_pos.mpr ⟨p,member⟩
  have size : (Columns.Dictionary.contents dict.1).card = s.epoch.live-1 := by
    rw [updated,Finset.card_erase_of_mem member,count]
  have counter : dict.1.size = s.epoch.live-1 := (Columns.Dictionary.size_eq_card _ repD).trans size
  have old := s.epoch.density
  have lg := Nat.log_le_clog 2 (s.epoch.live+1)
  rw [count,Nat.log2_eq_log_two] at dtime
  have hpot := Nat.mul_le_mul_left (2*hp.factor+10) (Rebuild.delete_credit s.epoch pos)
  have logpos : 1 ≤ logBudget s.epoch.live := Nat.le_add_right 1 _
  obtain ⟨ok,del⟩ := hp.delete_ok rep p member
  by_cases due : s.epoch.rebuildDue
  · let xs := (collect dict.1 []).ret
    have ⟨nd,es,el⟩ := enumeration dict.1 repD
    have en := (collect_spec dict.1 []).2
    have ⟨built,bc⟩ := load_ok hp xs hp.empty_rep nd (by simp)
    have xslen : xs.length = s.epoch.live-1 := el.trans counter
    change hp.rep (load hp hp.empty xs).ret (∅ ∪ xs.toFinset) (0+xs.length) at built
    simp only [Finset.empty_union,Nat.zero_add] at built
    rw [show xs.toFinset = _ from es,xslen] at built
    have sz := hp.space_bound rep
    simp only [erase,due,ite_true]
    refine ⟨⟨repD,by simpa [Epoch.delete,due] using size,by simpa [Epoch.delete,due] using built⟩,updated,?_⟩
    rw [hp.empty_credit,Nat.zero_add,xslen] at bc
    have spaid : hp.factor*(1+s.epoch.history) ≤ hp.factor*(2*(s.epoch.live-1))+3*hp.factor := by
      have hle : 1+s.epoch.history ≤ 2*(s.epoch.live-1)+3 := by omega
      simpa [Nat.mul_add,Nat.mul_comm 3] using Nat.mul_le_mul_left hp.factor hle
    have slog := Nat.mul_le_mul_left (s.epoch.live-1)
      (show 1 ≤ logBudget (s.epoch.live-1) from Nat.le_add_right 1 _)
    have stiff := Nat.mul_le_mul_left hp.factor slog
    change dict.2+(collect dict.1 []).time+(load hp hp.empty xs).time+hp.space s.heap+3+
      (hp.potential _+(2*hp.factor+10)*s.epoch.delete.potential) ≤ _
    unfold credit
    rw [Epoch.rebuildCost,ite_eq_left due] at hpot
    rw [counter] at en
    -- Amortize old heap space against the same size-times-logarithm reserve.
    have poslog : (s.epoch.live-1)*logBudget (s.epoch.live-1) ≥ 2*(s.epoch.live-1) := by
      by_cases zero : s.epoch.live-1 = 0
      · simp [zero]
      · have cl := Nat.clog_mono_right 2 (by omega : 2 ≤ s.epoch.live-1+1)
        have two : Nat.clog 2 2 = 1 := by decide
        rw [two] at cl
        have hl : 2 ≤ logBudget (s.epoch.live-1) := by unfold logBudget; omega
        simpa [Nat.mul_comm 2] using Nat.mul_le_mul_left (s.epoch.live-1) hl
    have scaled := Nat.mul_le_mul_left hp.factor poslog
    have db : dict.2 ≤ 4*logBudget s.epoch.live+2 := by unfold logBudget; omega
    have fpos := Nat.mul_le_mul_left hp.factor logpos
    change (load hp hp.empty xs).time + hp.potential (load hp hp.empty xs).ret ≤ _ at bc
    change dict.2+(collect dict.1 []).time+(load hp hp.empty xs).time+hp.space s.heap+3+
        (hp.potential (load hp hp.empty xs).ret+(2*hp.factor+10)*s.epoch.delete.potential) ≤ _
    clear ok del
    ring_nf at hpot bc sz spaid scaled slog fpos ⊢
    omega
  · simp only [erase,due,ite_false]
    refine ⟨⟨repD,by simpa [Epoch.delete,due] using size,by change hp.rep _ (Columns.Dictionary.contents dict.1) _; rw [updated]; simpa [Epoch.delete,due] using ok⟩,updated,?_⟩
    change dict.2+(hp.delete s.heap p).time+2+(hp.potential _+(2*hp.factor+10)*s.epoch.delete.potential) ≤ _
    simp only [Epoch.rebuildCost,due,ite_false,Nat.zero_add] at hpot
    have db : dict.2 ≤ 4*logBudget s.epoch.live+2 := by unfold logBudget; omega
    unfold credit; nlinarith

theorem space_bound (hp : VerticalHeap H D) {s : State H} (vs : s.Valid hp) :
    hp.space s.heap + s.members.size+2 ≤ (2*hp.factor+3)*(s.epoch.live+1) := by
  have sz := hp.space_bound vs.2.2
  have reg := (Columns.Dictionary.size_eq_card _ vs.1).trans vs.2.1
  have hist := s.epoch.density
  nlinarith [Nat.mul_le_mul_left hp.factor hist]

end SecondaryStore
end DCH.IntervalTree
