module
public import DCH.Unified.Merger.SplitterFast.Boundary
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

open ProtectedSearch (probe probe_spec)

def savedBlocks (p q n : ℕ) := scale*(p+q)+moveFee*n
def advanceLoop (o : Program) := loop (seq moveCode (edge o))
def advanceCode (o : Program) := seq (edge o) (advanceLoop o)

def Stopped (s : Mem) (orig xs ys zs : List Item) (c : ProtectedColoring orig.length) :=
  s.reg 29 = .nil ∧
  ((s.reg 21 = .nil ∧ SplitterJoin.Valid c xs.length (xs.length+ys.length) ∧ ∀ i, ¬c.Uncolored i) ∨
    (∃ i, c.Uncolored i ∧ (i = xs.length ∨ i = xs.length+1) ∧
      s.reg 21 = ptr (xs ++ ys ++ zs) i ∧ s.reg 15 = num (i-xs.length)))

variable {s : Mem} {orig xs ys zs : List Item} {p q cost : ℕ} {a g b f : Rows}
  {c : ProtectedColoring orig.length} {oracle : Program}

theorem paid_move {w k p' z n : ℕ}
    (fee : w+scale*p' ≤ scale*p+K_del*(extendCost+10)+28)
    (tail : k+(1+cost)*z ≤ (1+cost)*(savedBlocks p' q n+50)) :
    2*cost+36+1+(w+1+k+2)+(1+cost)*z ≤ (1+cost)*(savedBlocks p q (n+1)+50) := by
  have h := Nat.mul_le_mul_left (1+cost) fee
  have m := Nat.le_mul_of_pos_left w (by omega : 0 < 1+cost)
  unfold savedBlocks at *
  rw [Nat.mul_succ moveFee]
  simp only [Nat.mul_add] at tail h ⊢
  have big : (1+cost)*(K_del*(extendCost+10)) + 100*(1+cost) ≤ (1+cost)*moveFee := by
    rw [moveFee,Nat.mul_add (1+cost) _ 100,Nat.mul_add (1+cost) packetFee,Nat.mul_comm 100];omega
  simp only [Nat.mul_add] at big
  omega

/-- The dynamic boundary loop, retaining ports 7 through 10 across mutations.
The oracle is free to overwrite its entire scratch bank on every call. -/
theorem advance_parts (u : Blocks s xs ys zs p q a g b f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) orig c)
    (eq : values (xs ++ ys ++ zs) = values orig)
    (valid : SplitterJoin.Valid c xs.length (xs.length+ys.length))
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ v t ls ms r h j w, Run (edge oracle) s v (2*cost+36) s.size ∧ v.size = s.size ∧
      Run (advanceLoop oracle) v t w (f.keys.card+2*length3 xs ys zs+1) ∧
      Blocks t ls ms zs r q h j b f ∧ values (ls ++ ms ++ zs) = values orig ∧
      Stopped t orig ls ms zs c ∧ ms.length ≤ ys.length ∧
      2*cost+36+1+w+(1+cost)*savedBlocks r q ms.length ≤ (1+cost)*(savedBlocks p q ys.length+50) := by
  induction ys generalizing s xs p a g
  all_goals
    obtain ⟨right,st⟩ := u.stage
    obtain ⟨v,go,k,seen⟩ := edge_runs st color eq
    have uv := u.keep k
    have sz := uv.size
    have chk := probe_spec valid.bracket (j:=xs.length) le_rfl valid.bracket.ordered
    cases e : probe c.inspect xs.length <;> rw [e] at seen chk
    case left => exact (lt_irrefl _ chk.1).elim
    case right =>
      try (simp at chk; done)
      all_goals
        rename_i i ys ih
        have lt : ∀ x ∈ xs, x.key < i.key := by
          rw [List.map_append,List.pairwise_append] at ord
          exact fun x hx => ord.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
        obtain ⟨y,j,r,h,d,w,step,uy,red,blue,_,fee⟩ := move_runs uv lt
        have co : Oracle oracle cost f (y.reg 4) (y.reg 5) orig c := by
          rw [red,blue,k.reg 4 (by decide),k.reg 5 (by decide)];exact color
        have nv : SplitterJoin.Valid c (xs ++ [⟨j,i.key,i.payload⟩] : List Item).length
            ((xs ++ [⟨j,i.key,i.payload⟩] : List Item).length+ys.length) := by
          constructor
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using chk.2
        obtain ⟨v',t,ls,ms,p',l,g',w',first,vs,more,ut,vals,out,len,paid⟩ :=
          ih uy co (by simpa [values] using eq) nv (by simpa using ord)
        have ne : v.reg 29 ≠ v.reg 27 := by simp [seen.dir,sideOf,tag,uv.left.null]
        have sy := uy.size
        refine ⟨v,t,ls,ms,p',l,g',_,go,k.fixed.size,(moreLoop ne (step.seq first) more).mono le_rfl ?_,
          ut,vals,out,by simp;omega,by rw [List.length_cons];have := paid_move fee paid;omega⟩
        simp only [length3,List.length_append,List.length_cons,List.length_nil] at sy sz ⊢
        omega
    all_goals
      have stop : v.reg 29 = .nil := seen.dir
      refine ⟨v,v,_,_,_,_,_,1,go,k.fixed.size,(doneLoop (stop.trans uv.left.null.symm)).mono
        le_rfl (by omega),uv,eq,⟨stop,?_⟩,le_rfl,by rw [Nat.mul_add (1+cost) _ 50];omega⟩
      first
      | exact .inl ⟨seen.item,valid,chk⟩
      | exact .inr ⟨_,chk.1,chk.2,by convert seen.item using 1; change ptr _ _ = ptr _ _; congr 1;rcases chk.2 with rfl|rfl <;> omega,seen.index⟩
