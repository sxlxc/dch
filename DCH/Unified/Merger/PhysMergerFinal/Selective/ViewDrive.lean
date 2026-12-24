module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Drive
public import DCH.Unified.Merger.SpineBack.PinDecodedRegisters
public import DCH.Unified.Merger.SpineCore.PinMaskedState
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Input
import Mathlib.Tactic

/-! Read a cell's polarity. Skip it in constant time on the lower lane and recover its high endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open FingerTree24Mut (Step)
open TieBookWrapper (bit)

def upper : Pin.Program := ifEq 18 20 (Pin.advance.toRoutine 20)
  (.seq 20 (savePin.toRoutine 20) (.seq 20 Pin.tickMasked (jump.toRoutine 20)))
def turn (d : Bool) : Pin.Program := .seq 20 ((checkSide d).toRoutine 20)
  (ifEq 22 23 (reset.toRoutine 20) upper)
def sweep (d : Bool) : Pin.Program := repeatWhileNeq 19 21 20 (turn d)

def Part (d : Bool) (s y : Machine) (n : ℕ) :=
  ∀ {t : Machine} {b : ℕ}, (sweep d).Runs y t b y.size →
    (sweep d).Runs s t (speed*n+b) s.size

theorem Part.step {t : Machine} {n : ℕ} (ne : s.reg 19 ≠ s.reg 21)
    (run : (turn d).Runs s y (Pin.rate + 30) s.size) (rest : Part d y t n) : Part d s t (n+1) := by
  intro _ _ tail
  exact (whileNeq_step ne run (rest tail)).mono
    (by rw [Nat.mul_succ]; unfold speed; omega) (by have := run.output_size; omega)

theorem Part.one (ne : s.reg 19 ≠ s.reg 21) (run : (turn d).Runs s y (Pin.rate + 30) s.size) :
    Part d s y 1 :=
  Part.step (n:=0) ne run (fun h => by simpa)

theorem Part.mono {n m : ℕ} (a : Part d s y n) (le : n ≤ m) : Part d s y m := by
  intro _ _ tail
  exact (a tail).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) le_rfl

structure Port (s : Machine) (word : Word) (zs post : List SiteData) : Prop where
  zero : s.reg 16 = .nil
  root : s.reg 17 = .nil
  lane : s.reg 18 = word
  cell : s.reg 19 = ptr (zs ++ post)
  nil : s.reg 20 = .nil
  stop : s.reg 21 = ptr post

variable {word : Word}

theorem Port.here (a : Port s word (z::zs) post) : s.reg 19 = .ptr z.addr := a.cell

theorem Port.cursor (a : Port s (Ends.first vs) zs post) :
    Cursor s .nil .nil (ptr post) vs (zs ++ post) :=
  ⟨a.zero,a.root,a.lane,a.cell,a.nil,a.stop⟩

theorem Port.ne (live : ViewGraph x r base g tab) (a : Port s word (z::zs) post)
    (chain : spine x = l ++ (z::zs ++ post)) : s.reg 19 ≠ s.reg 21 := by
  have un := unique live.origin.choose_spec.1
  simp only [Extract.addresses,chain,List.map_append,List.cons_append,List.map_cons] at un
  rw [a.cell,a.stop]
  exact beforeStop un

theorem load_side (live : ViewGraph x r base g tab) (sv : Survey x r g τ c)
    (st : Pin.State x g h) (sp : Split s.heap h f)
    (mz : z ∈ spine x) (a : Port s word (z::zs) post) (d) :
    ∃ t, ((checkSide d).toRoutine 20).Runs s t 10 s.size ∧ t.heap = s.heap ∧
      Port t word (z::zs) post ∧ (t.reg 22 = t.reg 23 ↔ d = z.polarity) := by
  obtain ⟨_,lk,lo,_⟩ := siteView live st.toMask mz
  obtain ⟨⟨_,read,_,p,_⟩,ma,_⟩ := (Compare.viewAccess live st.toMask sp).bound z
    ((spine_scan x).sub mz) z.lo (by simp)
  obtain ⟨_,cache,get⟩ := st.read (live.placed.cache z.lo.vertex (List.mem_toFinset.mpr ma))
  have q := get 3 (by decide)
  change _ = bit z.lo.vertex.side at q
  rw [sv.origin z mz ma] at q
  let t := (s.put 23 (bit z.polarity)).put 22 (bit d)
  have ev : (checkSide d).exec s = some t := by
    simp +decide [checkSide,Step.seqList,Step.exec,Store.put,t,a.here,sp.read lk,lo,read,p,
      sp.read cache,q,bit]
  refine ⟨t,(Step.sound _ _ ev).1.mono (by cases d <;> decide) le_rfl,rfl,
    ⟨a.zero,a.root,a.lane,a.cell,a.nil,a.stop⟩,?_⟩
  change bit d = bit z.polarity ↔ _
  cases d <;> cases z.polarity <;> simp [bit]

theorem lower_turn (live : ViewGraph x r base g tab) (sv : Survey x r g τ c)
    (st : Pin.State x g h) (sp : Split s.heap h f)
    (a : Port s word (z::zs) post) (chain : spine x = l ++ (z::zs ++ post))
    (same : d = z.polarity) :
    ∃ t, Part d s t 1 ∧ t.heap = s.heap ∧
      Port t (.ptr z.hi.vertex.addr) zs post ∧ z.hi.vertex ∈ x.all := by
  have mz : z ∈ spine x := by simp [chain]
  obtain ⟨u,load,hp,b,eq⟩ := load_side live sv st sp mz a d
  obtain ⟨row,lk,_,hi⟩ := siteView live st.toMask mz
  obtain ⟨⟨_,read,_,_,_,p⟩,ma,_⟩ := (Compare.viewAccess live st.toMask sp).bound z
    ((spine_scan x).sub mz) z.hi (by simp)
  obtain ⟨_,get,_,nxt⟩ := st.links l z (zs++post) chain
  cases Option.some.inj (lk.symm.trans get)
  let t := (u.put 18 (.ptr z.hi.vertex.addr)).put 19 (ptr (zs++post))
  have ev : reset.exec u = some t := by
    simp +decide [reset,Step.seqList,Step.exec,Store.put,t,b.here,hp,sp.read lk,hi,read,p,nxt,ptr,front,-List.map_append]
  refine ⟨t,Part.one (a.ne live chain) ?_,hp,⟨b.zero,b.root,rfl,rfl,b.nil,b.stop⟩,ma⟩
  have step : (ifEq 22 23 (reset.toRoutine 20) upper).Runs u t (10+1) u.size :=
    (ifEq_true (eq.mpr same) (Step.sound _ 20 ev).1).mono (by decide) (max_le le_rfl le_rfl)
  exact (Routine.seq_runs 20 load step).mono (by omega) (max_le le_rfl load.output_size)

theorem no_vertex (live : ViewGraph x r base g tab) (sv : Survey x r g τ c)
    (st : Pin.State x g h) (sp : Split s.heap h f)
    (a : Port s .nil (z::zs) post) (chain : spine x = l ++ (z::zs ++ post))
    (diff : d ≠ z.polarity) :
    ∃ t, Part d s t 1 ∧ t.heap = s.heap ∧ Port t .nil zs post := by
  have mz : z ∈ spine x := by simp [chain]
  obtain ⟨u,load,hp,b,eq⟩ := load_side live sv st sp mz a d
  obtain ⟨_,lk,_,nxt⟩ := st.links l z (zs++post) chain
  let t := u.put 19 (ptr (zs++post))
  have ev : Pin.advance.exec u = some t := by
    simp [Pin.advance,Step.exec,b.here,hp,sp.read lk,nxt,t,ptr,front,-List.map_append]
  refine ⟨t,Part.one (a.ne live chain) ?_,hp,b.zero,b.root,b.lane,rfl,b.nil,b.stop⟩
  have q : upper.Runs u t 2 u.size :=
    (ifEq_true (b.lane.trans b.nil.symm) (Step.sound _ 20 ev).1).mono le_rfl (max_le le_rfl le_rfl)
  have step : (ifEq 22 23 (reset.toRoutine 20) upper).Runs u t (2+1) u.size :=
    (ifEq_false (mt eq.mp diff) q).mono le_rfl (max_le le_rfl le_rfl)
  exact (Routine.seq_runs 20 load step).mono (by omega) (max_le le_rfl load.output_size)

end DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
