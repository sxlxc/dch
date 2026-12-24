module
public import DCH.Unified.Merger.SplitterFast.Cells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

open Splitter.Full (below peel revLoop reverse_runs)
def prependStep : Code := Routine.seq 27 (takeCell.toRoutine 27) growLeft
def prependLoop : Code := repeatWhileNeq 31 27 27 prependStep
def prependCode : Code := Routine.seq 27 (Assignment.routine (.clear 30) 10) <|
  Routine.seq 27 revLoop <| Routine.seq 27 (Assignment.routine (.copy 30 31) 10) prependLoop

variable {s : Mem} {xs ys zs : List Item} {p : ℕ} {a f g : Rows}

theorem prepend_loop (a₀ : Ready s xs p a g) (packet : Packet f ys g)
    (cursor : s.reg 31 = firstPtr ys) (ord : ((ys.reverse ++ xs).map Item.key).Pairwise (· < ·)) :
    ∃ t us q h w, prependLoop.Runs s t w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      Ready t us q h f ∧ values us = values (ys.reverse ++ xs) ∧
      w+C_pot_ins*q ≤ C_pot_ins*p+(extendCost+12)*ys.length+1 := by
  induction ys generalizing s xs p a g with
  | nil =>
    cases packet
    have := a₀.size_le
    exact ⟨s,xs,p,a,1,(whileNeq_done (body:=prependStep) (g:=27)
      (cursor.trans a₀.null.symm)).mono le_rfl (by simp;omega),a₀,by simp,by simp;omega⟩
  | cons i ys ih =>
    have ptr : s.reg 31 = .ptr i.addr := cursor
    have size := a₀.size_le
    rw [packet.card,List.length_cons] at size
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at ord
    have lt : ∀ x ∈ xs, i.key < x.key := by
      rw [List.map_append,List.pairwise_append,List.map_cons,List.pairwise_cons] at ord
      exact fun x hx => ord.2.1.1 _ (List.mem_map_of_mem hx)
    cases packet with
    | cons tail fresh key pay next =>
      obtain ⟨u,read,op,k,v,cur,_,card⟩ := readCell a₀ ptr fresh key pay next tail
      obtain ⟨y,b,r,h,w,step,o,keep,fee⟩ := growLeft_runs op k v lt
      obtain ⟨t,us,q,l,j,loop,tree,eq,cost⟩ := ih o tail (keep.1.trans cur) (by simpa using ord)
      have yy := o.size_le
      rw [card,List.length_cons] at yy
      have ne : s.reg 31 ≠ s.reg 27 := by simp [ptr,a₀.null]
      refine ⟨t,us,q,l,_,(whileNeq_step ne (Routine.seq_runs 27 read step) loop).mono le_rfl ?_,
        tree,by simpa [values] using eq,?_⟩
      · rw [card,List.length_cons,List.length_cons];omega
      · rw [List.length_cons,Nat.mul_succ];omega

def packetFee := K_del * (extendCost+12) + 9

theorem prepend_runs (a₀ : Ready s xs p a g) (pkt : Packet f ys g)
    (cur : s.reg 31 = firstPtr ys) (ord : ((ys ++ xs).map Item.key).Pairwise (· < ·)) :
    ∃ t us q h w, prependCode.Runs s t w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      Ready t us q h f ∧ values us = values (ys ++ xs) ∧
      w+scale*q ≤ scale*p+packetFee*ys.length+K_del+6 := by
  let u := s.put 30 .nil
  have init : (Assignment.routine (.clear 30) 10).Runs s u 1 s.size := Assignment.runs rfl
  have full := framePacket pkt a₀.disj
  obtain ⟨v,run,rev,head,stable⟩ := reverse_runs full .nil (s:=u) a₀.heap
    (by simp +decide [u,Store.put,cur]) (by simp [u,Store.put,firstPtr,optPtr])
    (by simp +decide [u,Store.put,a₀.null])
  simp only [List.append_nil] at rev head
  have df : a.Disjoint f := fun i m n => a₀.disj i m (below pkt n)
  obtain ⟨b,pkt',dis,heap⟩ := peel rev df
  let z := v.put 31 (v.reg 30)
  have cp : (Assignment.routine (.copy 30 31) 10).Runs v z 1 v.size := Assignment.runs rfl
  have keep (i : Fin 32) (n : i ≠ 6) (l : i.val < 30) : z.reg i = s.reg i := by
    simp [z,u,Store.put,Function.update_of_ne (show i ≠ 31 by omega),stable i n l,
      Function.update_of_ne (show i ≠ 30 by omega)]
  have oz : Ready z xs p a b :=
    ⟨by rw [keep 0 (by decide) (by decide)];exact a₀.shape,heap,dis,
      (keep 24 (by decide) (by decide)).trans a₀.left,(keep 25 (by decide) (by decide)).trans a₀.right,
      (keep 27 (by decide) (by decide)).trans a₀.null,
      (keep 28 (by decide) (by decide)).trans a₀.unit⟩
  obtain ⟨t,us,q,h,w,loop,o,eq,fee⟩ := prepend_loop oz pkt'
    (by simp [z,Store.put,head]) (by simpa using ord)
  rw [List.reverse_reverse] at eq
  rw [List.length_reverse,Nat.add_assoc (C_pot_ins*p)] at fee
  have cost := scaled fee
  unfold scale
  rw [Nat.mul_add K_del,←Nat.mul_assoc,mul_one] at cost
  have sz := a₀.size_le
  rw [pkt.card] at sz
  have vu := run.output_size
  have uu : u.size = s.size := rfl
  refine ⟨t,us,q,h,_,(Routine.seq_runs 27 init (Routine.seq_runs 27 run
    (Routine.seq_runs 27 cp loop))).mono le_rfl ?_,o,eq,?_⟩
  · rw [List.length_reverse];omega
  · rw [packetFee,Nat.add_mul];omega
