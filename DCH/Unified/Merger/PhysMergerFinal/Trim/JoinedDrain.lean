module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Scanned
import Mathlib.Tactic

/-! Opening a joined splitter for a one-sided cut. A westward cut moves
the fresh deque to the left tree, an eastward cut moves it to the right.
The deque credit pays for this transfer in either direction. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep)
open SplitterFast
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}
  {es : Entries} {c : ProtectedColoring es.length}

def appendDeque : Code := repeatWhileNeq 31 27 27 shiftCell

theorem append_runs (u : SplitterFast.Ready s xs p a g) (pkt : Packet f ys g)
    (cur : s.reg 31 = firstPtr ys)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ t rs q h w, appendDeque.Runs s t w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      SplitterFast.Ready t rs q h f ∧ values rs = values (xs ++ ys) ∧
      w+scale*q ≤ scale*p+packetFee*ys.length+1 := by
  induction ys generalizing s xs p a g with
  | nil =>
    cases pkt
    have := u.size_le
    exact ⟨s,xs,p,a,1,(whileNeq_done (body:=shiftCell) (g:=27)
      (cur.trans u.null.symm)).mono le_rfl (by simp;omega),u,by simp,by simp;omega⟩
  | cons i ys ih =>
    have less : ∀ x ∈ xs, x.key < i.key := by
      rw [List.map_append,List.pairwise_append] at ord
      exact fun _ hx => ord.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
    obtain ⟨v,j,r,h,k,w,go,op,pk,pos,_,bill⟩ := shiftCell_runs u pkt cur less
    obtain ⟨t,rs,q,out,time,tail,last,eq,cost⟩ := ih op pk pos
      (by simpa [List.map_append] using ord)
    have ne : s.reg 31 ≠ s.reg 27 := by rw [cur,u.null];simp [firstPtr,optPtr]
    refine ⟨t,rs,q,out,_,(whileNeq_step ne go tail).mono le_rfl ?_,last,?_,?_⟩
    · have := go.input_size
      have := tail.input_size
      simp only [List.length_append,List.length_cons,List.length_nil] at *
      omega
    · simpa [values] using eq
    have pay := Full.scaled (show w+C_pot_ins*r ≤ C_pot_ins*p+(extendCost+10) by omega)
    have le : K_del*(extendCost+10)+2 ≤ packetFee := by
      have := Nat.mul_le_mul_left K_del (show extendCost+10 ≤ extendCost+12 by omega)
      unfold packetFee
      omega
    rw [List.length_cons,Nat.mul_succ]
    unfold scale at *
    omega

def pins : List (Fin 32) := [7,8,9]

theorem retain_side {code : Code} {w peak : ℕ}
    (run : code.Runs s t w peak) (u : SplitterFast.Ready t xs p a (b ∪ f))
    (v : Side s.reg ys q b) (dis : b.Disjoint f) :
    ∃ z, Run (protect code pins) s z (w+12) peak ∧ Pair z xs ys p q a b f := by
  refine ⟨_,protect_runs pins (by decide) run,⟨?_,?_,dis⟩⟩
  · refine ⟨?_,u.heap,u.disj,?_,?_,?_,?_⟩ <;>
      simp +decide [overlay,pins,u.shape,u.left,u.right,u.null,u.unit]
  constructor <;> simp +decide [overlay,pins,v.shape,v.left,v.right]

def drain (back : Bool) : ClosedTree.Program :=
  if back then seq (protect appendDeque pins) flipCode
  else seq flipCode (seq (protect prependCode pins) flipCode)

def fee := K_del+80

theorem west (u : Blocks s xs ys zs p q a g b f)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ t rs p' h w, Run (drain true) s t w (f.keys.card+2*length3 xs ys zs+1) ∧
      Pair t zs rs q p' b h f ∧ values rs = values (xs ++ ys) ∧
      w+scale*p' ≤ scale*p+packetFee*ys.length+fee := by
  obtain ⟨v,rs,p',h,w,go,main,vals,cost⟩ := append_runs u.left u.packet u.cursor ord
  obtain ⟨r,run,pair⟩ := retain_side go main u.side u.dis
  obtain ⟨t,flip,k⟩ := flip_runs r
  have sz : r.size ≤ (b ∪ f).keys.card+2*(xs.length+ys.length)+1 := Full.Run.output run
  refine ⟨t,rs,p',h,_,(run.seq (lifted flip)).mono le_rfl ?_,pair.flip k,vals,?_⟩
  · rw [rows_union_card u.dis] at sz ⊢
    have := u.side.card
    unfold length3
    omega
  unfold fee
  omega

theorem east (u : Blocks s xs ys zs p q a g b f)
    (ord : ((ys ++ zs).map Item.key).Pairwise (· < ·)) :
    ∃ t rs q' h w, Run (drain false) s t w (f.keys.card+2*length3 xs ys zs+1) ∧
      Pair t xs rs p q' a h f ∧ values rs = values (ys ++ zs) ∧
      w+scale*q' ≤ scale*q+packetFee*ys.length+fee := by
  obtain ⟨v,flip,k⟩ := flip_runs s
  obtain ⟨_,main,pkt,side,dis,cur⟩ := u.turn k
  obtain ⟨r,rs,q',h,w,go,next,vals,cost⟩ := prepend_runs main pkt cur ord
  obtain ⟨d,run,pair⟩ := retain_side go next side dis
  obtain ⟨t,rev,fl⟩ := flip_runs d
  have sz : d.size ≤ (a ∪ f).keys.card+2*(zs.length+ys.length)+1 := Full.Run.output run
  refine ⟨t,rs,q',h,_,((lifted flip).seq (run.seq (lifted rev))).mono le_rfl ?_,pair.flip fl,vals,?_⟩
  · rw [rows_union_card dis] at sz ⊢
    have := u.size
    have := u.left.card_le
    unfold length3 at *
    omega
  unfold fee
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
