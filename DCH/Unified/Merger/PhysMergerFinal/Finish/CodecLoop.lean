module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecTurn
import Mathlib.Tactic

/-! The codec runs in one forward pass, with no allocations. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

def output (x : Data) (enc : Bool) (vs : List Loc) (g : Heap) (v : Loc) (row : Row) :=
  if Deep x v.addr then g.insert v.addr (compress (Masked x enc vs) v.addr row) else g

theorem progress (mask : Progress x enc (v::vs) h g) (rd : h.lookup v.addr = some row) :
    Progress x enc vs h (output x enc vs g v row) := by
  apply advance mask _ rd
  · by_cases hit : Deep x v.addr
    · simp [output,hit]
    have off : ¬ Masked x enc (v::vs) v.addr := fun z => hit z.1
    rw [output,ite_eq_right hit,mask.keep off,rd,compress_keep (fun z => hit z.1)]
  intro i ne
  unfold output
  split
  · exact Finmap.lookup_insert_of_ne _ ne
  rfl

theorem turn_run (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Progress x enc (v::(tail++ys)) h s.heap)
    (nd : ((v::(tail++ys)).map Loc.addr).Nodup)
    (start : Starts s pre (v::tail)) :
    ∃ t, ((turn enc).toRoutine 6).Runs s t 18 s.size ∧
      Progress x enc (tail++ys) h t.heap ∧ Starts t (pre++[v]) tail ∧ Into s t := by
  obtain ⟨row,rd,n,key⟩ := a.cell d pre v tail lane
  have off : v.addr ∉ (tail++ys).map Loc.addr := (List.nodup_cons.mp nd).1
  let next := front (tail.map Loc.addr)
  let t := loaded s next (optPtr v.shortcut)
  let u := if enc then t.put 8 (after tail) else t
  let z : Mem := ⟨u.reg,output x enc (tail++ys) s.heap v row⟩
  have body : (turn enc).exec s = some ((z.put 5 (z.reg 4)).put 2 (z.reg 3)) := by
    cases enc
    · apply turn_exec (v:=v) start.1 (mask.read rd)
        ((compress_other (by decide)).trans n) rfl
      have e := expand_exec a lane mask start rd key
      by_cases hit : Deep x v.addr <;> simpa [z,u,output,Masked,compress,off,t,next,hit,loaded,Store.put,-List.map_append,-List.mem_map] using e
    apply turn_exec (v:=v) start.1 (at_cursor mask rd) n key
    have e := pack_exec a lane mask start rd
    by_cases hit : Deep x v.addr <;> simpa [z,u,output,Masked,compress,off,t,next,hit,loaded,Store.put,-List.map_append,-List.mem_map] using e
  have bound : (turn enc).cost ≤ 18 := by cases enc <;> decide
  have room : (turn enc).allocs = 0 := by cases enc <;> decide
  refine ⟨_,(Step.sound _ 6 body).1.mono bound (by rw [room,Nat.add_zero]),
    progress mask rd,?_⟩
  cases enc <;> simp +decide [Starts,Ready,Into,z,u,t,next,loaded,Store.put,before,
    start.2.2.1,start.2.2.2]

def scan (enc : Bool) : Code := repeatWhileNeq 2 6 6 ((turn enc).toRoutine 6)

theorem scan_run (a : Rows x root h) (lane : x.lane d = pre ++ tail)
    (mask : Progress x enc (tail++ys) h s.heap)
    (nd : ((tail++ys).map Loc.addr).Nodup)
    (start : Starts s pre tail) :
    ∃ t, (scan enc).Runs s t (20*tail.length+1) s.size ∧
      Progress x enc ys h t.heap ∧ Into s t := by
  induction tail generalizing pre s with
  | nil =>
    have cur : s.reg 2 = .nil := start.1
    exact ⟨s,whileNeq_done (cur.trans start.2.2.1.symm),mask,rfl,rfl⟩
  | cons v tail ih =>
    obtain ⟨t,go,progress,gates,both⟩ := turn_run a lane mask nd start
    obtain ⟨u,rest,done,keep⟩ := ih (pre:=pre++[v]) (by simp [lane]) progress
      (List.nodup_cons.mp nd).2 gates
    have pos : s.reg 2 = .ptr v.addr := start.1
    have ne : s.reg 2 ≠ s.reg 6 := by rw [pos,start.2.2.1];simp
    exact ⟨u,(whileNeq_step ne go rest).mono (by simp;omega) (by simpa using go.output_size),
      done,keep.1.trans both.1,keep.2.trans both.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
