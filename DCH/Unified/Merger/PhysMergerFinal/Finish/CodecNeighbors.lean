module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPeel
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStable
import Mathlib.Tactic

/-! The physical candidate reader sees both neighbors with the correct pointers. Only these two entries of the mask can change. -/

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

open Extract

theorem pivot_row (lay : HistoricalLayout x root I K u h)
    (eq : x.lane d = pre ++ l::v::r::tail) : ∃ row, h.lookup v.addr = some row ∧
    row 3 = .ptr l.addr ∧ row 1 = .ptr r.addr ∧ row 7 = optPtr v.shortcut := by
  obtain ⟨_,_,_,live,ov⟩ := lay.physical
  have lt : pre.length+1 < (x.lane d).length := by simp [eq]
  have atP : (x.lane d)[pre.length+1] = v := by simp [eq,List.getElem_append_right]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [atP] at lk
  have mp : v ∈ x.all := inAll (b:=d) (by simp [eq])
  have loc := loc_read live ov mp (live.placed.loc _ (List.mem_toFinset.mpr mp) _ lk)
  have before : prev ((x.lane d).map Loc.addr) (pre.length+1) = .ptr l.addr := by
    rw [prev,eq,List.map_append,List.map_cons,←List.singleton_append,
      ←List.append_assoc,show pre.length+1 = (pre.map Loc.addr ++ [l.addr]).length by simp,
      List.take_left]
    simp [optPtr]
  have after : next ((x.lane d).map Loc.addr) (pre.length+1) = .ptr r.addr := by
    rw [next,eq,List.map_append,List.getElem?_append_right (by simp;omega)]
    simp [optPtr,show pre.length+1+1-pre.length = 2 by omega]
  rw [before,after] at loc
  exact ⟨_,loc,rfl,rfl,rfl⟩

def maskedMark (x : Data) (v : Loc) : Word :=
  if Deep x v.addr then .scalar 1 else optPtr v.shortcut

def peeled (x : Data) (l r : Loc) (i : ℕ) := Deep x i ∧ i ≠ l.addr ∧ i ≠ r.addr

def peel : Code := (Step.seq (peelAt false) (peelAt true)).toRoutine 8

theorem peel_runs (lay : HistoricalLayout x root I K u h) (ends : TaggedCuts x)
    (eq : x.lane d = pre ++ l::v::r::tail)
    (mask : Compressed x h g) (sp : Split s.heap g f) (ptr : s.reg 0 = .ptr v.addr)
    (off : ¬Deep x v.addr) :
    ∃ t k, peel.Runs s t 24 s.size ∧ Split t.heap k f ∧ Packed (peeled x l r) h k ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      located false t l.addr (maskedMark x l) ∧ located true t r.addr (maskedMark x r) := by
  obtain ⟨_,rd,left,right,slot⟩ := pivot_row lay eq
  have a := of_layout lay ends
  have adj : x.lane d = (pre++[l]) ++ v::r::tail := by simp [eq]
  obtain ⟨_,lr,_,lf⟩ := a.cell d pre l _ eq
  obtain ⟨_,rr,_,rf⟩ := a.cell d (pre++[l,v]) r tail (by simp [eq])
  obtain ⟨y,k,take,cut,mask',keep,low⟩ := peelAt_exec (east:=false) (i:=l.addr)
    mask sp ptr rd off left lr (by rw [lf];exact opt_one) (fun m =>
      by rw [slot,lf,a.neighbor eq (.inl m)])
  obtain ⟨t,w,go,done,pack,rest,high⟩ := peelAt_exec (east:=true) (i:=r.addr)
    mask' cut ((keep 0 (by decide) (by decide) (by decide) (by decide)).trans ptr)
    rd (fun m => off m.1) right rr (by rw [rf];exact opt_one) (fun m =>
      by rw [slot,rf,a.neighbor adj (.inr m.1)])
  have ex : (Step.seq (peelAt false) (peelAt true)).exec s = some t := by
    rw [Step.exec,take,Option.bind_some,go]
  have run := (Step.sound _ 8 ex).1
  rw [show (Step.seq (peelAt false) (peelAt true)).allocs = 0 by decide,Nat.add_zero] at run
  refine ⟨t,w,run.mono (by decide) le_rfl,done,
    pack.change (fun _ _ => and_assoc),?_,?_,?_,?_,?_⟩
  · exact (rest 0 (by decide) (by decide) (by decide) (by decide)).trans
      (keep 0 (by decide) (by decide) (by decide) (by decide))
  · exact (rest 1 (by decide) (by decide) (by decide) (by decide)).trans
      (keep 1 (by decide) (by decide) (by decide) (by decide))
  · exact (rest 9 (by decide) (by decide) (by decide) (by decide)).trans
      (keep 9 (by decide) (by decide) (by decide) (by decide))
  · refine ⟨(rest 2 (by decide) (by decide) (by decide) (by decide)).trans low.1,
      ((rest 6 (by decide) (by decide) (by decide) (by decide)).trans low.2).trans ?_⟩
    by_cases n : Deep x l.addr <;> simp [maskedMark,compress,n,lf]
  refine ⟨high.1,high.2.trans ?_⟩
  have diff : r.addr ≠ l.addr := by
    have nd := a.lane d
    simp only [eq,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons,
      List.mem_cons,not_or] at nd
    exact Ne.symm nd.2.1.1.2.1
  by_cases n : Deep x r.addr <;> simp [maskedMark,compress,without,n,rf,diff]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
