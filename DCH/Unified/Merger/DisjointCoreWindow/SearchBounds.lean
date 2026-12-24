module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningRanges
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SearchFence
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.SearchBounds
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DisjointCoreTwoPhase DisjointCoreBack.LocalSearch TaggedLane
variable {d : WindowData} {h : Heap}

private theorem unchanged {i : ℕ} {row : Row} {k : Fin 10} (rd : h.lookup i = some row)
    (eq : row k = .nil) : h.insert i (Function.update row k .nil) = h := by
  rw [←eq,Function.update_eq_self]
  apply Finmap.ext_lookup
  intro j
  by_cases ne : j = i
  · subst j;rw [Finmap.lookup_insert,rd]
  exact Finmap.lookup_insert_of_ne _ ne

structure Full (br : SearchBracket d) : Prop where
  west : br.west = d.lane false
  east : br.east = d.lane true
  ll : br.westWindow.loPtr = .nil
  lh : br.westWindow.hiPtr = .nil
  rl : br.eastWindow.loPtr = .nil
  rh : br.eastWindow.hiPtr = .nil

/-- Both padded lanes are already terminated. Cutting the outermost two
links therefore preserves every row, including all directed bypasses. -/
theorem full {J : Inputs} {G : Finset Point}
    (src : ∀ b, (d.lane b).map Loc.point = source J G b)
    (paths : ∀ b, ∃ j, Tagged h (d.lane b) j) :
    ∃ br : SearchBracket d, Full br ∧ br.Stored h ∧ br.fence.cut h = h := by
  have len (b) : 4 ≤ (d.lane b).length := by
    have m := congrArg List.length (src b)
    cases b <;> simp [source,CertRefine.PerturbBridge.wrap] at m <;> omega
  obtain ⟨left,wl⟩ := paths false
  obtain ⟨right,er⟩ := paths true
  obtain ⟨pre,l,u,west⟩ : ∃ pre l u, d.lane false = (pre ++ [l]) ++ [u] := by
    have n := len false
    generalize d.lane false = vs at n ⊢
    cases vs using List.reverseRecOn with
    | nil => simp at n
    | append_singleton xs u =>
      cases xs using List.reverseRecOn with
      | nil => simp at n
      | append_singleton pre l => exact ⟨_,_,_,rfl⟩
  obtain ⟨v,tail,east⟩ : ∃ v tail, d.lane true = v :: tail := by
    have n := len true
    cases e : d.lane true with
    | nil => simp [e] at n
    | cons => exact ⟨_,_,rfl⟩
  obtain ⟨a,b,_,_,one⟩ := TaggedLane.read wl west
  obtain ⟨c,k,_,_,two⟩ := TaggedLane.read er (l:=[]) east
  have ne : u.node ≠ v.node := by
    intro eq
    rw [eq] at one
    have bad := congrFun (Option.some.inj (one.symm.trans two)) 3
    change before (pre ++ [l]) = before [] at bad
    simp [before,optPtr] at bad
  let fence : Fence := ⟨u.node,v.node,searchRow u (before (pre ++ [l])) (after []) a b,
    searchRow v (before []) (after tail) c k,ne⟩
  have live : fence.live h := ⟨one,two⟩
  have same : fence.cut h = h := by
    rw [Fence.cut,unchanged live.1 (k:=4) rfl,unchanged live.2 (k:=3) rfl]
  let pos : SearchPosition := ⟨⟨0,0,(d.lane false).length⟩,⟨0,0,(d.lane true).length⟩⟩
  let br : SearchBracket d := ⟨d.lane false,d.lane true,fence,⟨[],by simp⟩,⟨[],rfl⟩,
    by simp [west,fence],by simp [east,fence],(fun b => if b then right else left),pos,
    ⟨le_rfl,lt_of_lt_of_le (by decide : 0 < 4) (len false)⟩,le_rfl,
    ⟨le_rfl,lt_of_lt_of_le (by decide : 0 < 4) (len true)⟩,le_rfl⟩
  refine ⟨br,⟨rfl,rfl,rfl,?_,rfl,?_⟩,⟨live,?_,?_⟩,same⟩
  · exact ite_eq_left rfl
  · exact ite_eq_left rfl
  · rw [show br.fence.cut h = h from same];exact wl
  rw [show br.fence.cut h = h from same];exact er

end DCH.Unified.Merger.DisjointCoreWindow.SearchBounds
