module

public import DCH.Unified.Merger.GuardWindow.Lookup
public import DCH.Unified.Merger.GuardWindow.Ranges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Cut
open DirectLinks SymbolicApply
variable {h : Rows 10} {bs : List Boundary} {headers : List Header} {marks : List (ℕ × Bool × ℕ)}

theorem of_thread (rep : SiteIndexRep h headers marks)
    (part : List.IsInfix (bs.map Boundary.addr) (headers.map Header.addr))
    (cache : ∀ b ∈ bs, h.lookup b.addr = some b.row ∧ b.row 5 = .scalar b.x) :
    ∃ z, Path h z bs ∧ (bs.map Boundary.addr).Nodup := by
  obtain ⟨pre,post,eq⟩ := part
  have nd := rep.unique
  have dll := rep.thread
  rw [← eq,List.append_assoc] at nd dll
  have suffix : ∃ w, DLL h sitePrev siteNext w (bs.map Boundary.addr ++ post) := by
    clear nd eq
    suffices ∀ v, DLL h sitePrev siteNext v (pre ++ (bs.map Boundary.addr ++ post)) →
        ∃ w, DLL h sitePrev siteNext w (bs.map Boundary.addr ++ post) from this _ dll
    clear dll
    induction pre with
    | nil => exact fun v d => ⟨v,d⟩
    | cons _ _ ih => exact fun _ d => ih _ d.2.2
  have tail := (List.nodup_append.mp nd).2.1
  refine ⟨Arena.front post .nil,?_,(List.nodup_append.mp tail).1⟩
  clear eq nd dll
  obtain ⟨w,link⟩ := suffix
  induction bs generalizing w with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨lk,x⟩ := cache b List.mem_cons_self
    obtain ⟨_,nxt,more⟩ := link
    obtain ⟨ne,unique⟩ := List.nodup_cons.mp tail
    refine ⟨lk,x,?_,?_,ih (fun a m => cache a (.tail _ m)) unique _ more⟩
    · rw [← at_read lk]
      change fieldAt h b.addr siteNext = _
      rw [nxt]
      cases bs <;> rfl
    cases post with
    | nil => simp [Arena.front]
    | cons c cs =>
      have neq : b.addr ≠ c := fun e => ne (List.mem_append_right _ (by simp [e]))
      simp [Arena.front,neq]

theorem decoded (dec : Word → Option SymShortcut) (h : Rows 10) (xs : Entries) :
    (decodeClipRoof dec h xs).length ≤ 3*xs.length+2 := by
  have proj (x : Patch.Entry) : (decodeEndpointProj dec h x).length ≤ 1 := by
    unfold decodeEndpointProj;split <;> first | simp | split
    all_goals first | simp | split <;> simp
  have single (x : Patch.Entry) : (decodeVertexNode h x).length ≤ 1 := by
    unfold decodeVertexNode;split <;> (try split_ifs) <;> simp
  have dual (x y : Patch.Entry) : (decodeEdgeNodes dec h x y).length ≤ 2 := by
    unfold decodeEdgeNodes
    split
    · simp
    next r _ =>
      cases dec (r 6) <;> cases dec (r 7) <;> simp
  have edge (ys : Entries) : (decodeClipEdges dec h ys).length ≤ 3*ys.length := by
    induction ys with
    | nil => simp [decodeClipEdges]
    | cons a ys ih =>
      have := single a
      cases ys with
      | nil => rw [decodeClipEdges];simp;omega
      | cons b ys =>
        have := dual a b
        rw [decodeClipEdges,List.length_append,List.length_append,List.length_cons];omega
  cases xs with
  | nil => simp [decodeClipRoof]
  | cons a ys =>
    have := edge (a::ys)
    have := proj a
    rw [decodeClipRoof,List.length_append,List.length_append]
    cases (a::ys).getLast? with
    | none => simp only [Option.elim_none,List.length_nil];omega
    | some x => have := proj x;simp only [Option.elim_some];omega

end Cut

end DCH.Unified.Merger.GuardWindow
