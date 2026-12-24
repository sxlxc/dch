module
public import DCH.Unified.Merger.DisjointCoreWindow.PublishRay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp SymbolicApply PointerBridgeSearch TaggedBridgeSearch
open MergerReplace.Search (model node atAddr)
open TieBookWrapper (Mem)

abbrev MarkList := List (ℕ × TaggedPoint)

variable {h : Heap} {ps : MarkList} {tag : ℕ → Word} {jump : Links}

theorem patch_next (ps : MarkList) : patchNextWord ps = front (ps.map Prod.fst) := by
  cases ps with
  | nil => rfl
  | cons x => cases x;rfl

theorem mark_rows (nd : (ps.map Prod.fst).Nodup)
    (rows : ∀ (l : MarkList) (i : ℕ) (p : TaggedPoint) (r : MarkList), ps = l ++ (i,p)::r → ∃ row, h.lookup i = some row ∧
      row 0 = .scalar p.pt.1 ∧ row 1 = .scalar p.pt.2 ∧ row 2 = .scalar (p.tag.code : ℝ) ∧
      row 4 = patchNextWord r) :
    PatchListRows h (patchNextWord ps) ps := by
  induction ps with
  | nil => trivial
  | cons x ps ih =>
    obtain ⟨i,p⟩ := x
    obtain ⟨row,lk,px,py,tag,next⟩ := rows [] i p ps rfl
    refine ⟨rfl,row,lk,px,py,tag,next,?_,nd⟩
    rw [next]
    exact ih (List.nodup_cons.mp nd).2 fun l j q r e =>
      rows ((i,p)::l) j q r (by rw [e];rfl)

theorem mark_chain (path : PtrChainTagged h (atAddr (ps.map Prod.fst)) tag
    ⟨model (ps.map Prod.snd),jump⟩) (nd : (ps.map Prod.fst).Nodup)
    {g : Heap} {w : Word} {ys} (bk : IncidentLane.Book h g w ys) :
    PatchListRows g (patchNextWord ps) ps := by
  apply mark_rows nd
  intro l i p r e
  have lt : l.length < (model (ps.map Prod.snd)).length := by simp [model,e]
  have lk := path.nodeRow l.length lt
  have pos : atAddr (ps.map Prod.fst) l.length = i := by simp [atAddr,e]
  rw [pos] at lk
  obtain ⟨row,read,eq⟩ := book_keep bk lk
  have at_ : node (ps.map Prod.snd) l.length = p := by simp [node,e]
  refine ⟨row,read,?_,?_,?_,?_⟩
  · rw [eq 0 (by decide)];change Word.scalar (node _ _).pt.1 = _;rw [at_]
  · rw [eq 1 (by decide)];change Word.scalar (node _ _).pt.2 = _;rw [at_]
  · rw [eq 2 (by decide)];change Word.scalar ((node _ _).tag.code : ℝ) = _;rw [at_]
  rw [eq 4 (by decide)]
  change (if l.length+1 = (ps.map Prod.snd).length then Word.nil
    else .ptr (atAddr (ps.map Prod.fst) (l.length+1))) = _
  cases r with
  | nil => simp [e,patchNextWord]
  | cons z r =>
    obtain ⟨j,q⟩ := z
    simp [e,patchNextWord,atAddr]

theorem IndexedPatch.markable {s t : Mem} {b : Bool} {xs : List Point} {f : Heap}
    (idx : IndexedPatch s t b xs f) :
    ∃ ps : MarkList, ps.map Prod.snd = packet false b xs ∧ ps.length = xs.length ∧
      s.reg 10 = patchNextWord ps ∧ PatchListRows t.heap (patchNextWord ps) ps := by
  obtain ⟨vs,ads,ys,pts,a,bk,_⟩ := idx.rows
  let ps := ads.zip (vs.map Loc.point)
  have ids : ps.map Prod.fst = ads := List.map_fst_zip (by simp [a.len])
  have val : ps.map Prod.snd = vs.map Loc.point := List.map_snd_zip (by simp [a.len])
  have len : ps.length = xs.length := by simpa [packet] using congrArg List.length (val.trans pts)
  have path : PtrChainTagged s.heap (atAddr (ps.map Prod.fst))
      (fun i => .ptr (atAddr (vs.map Loc.addr) i)) ⟨model (ps.map Prod.snd),fun _ _ => none⟩ := by
    rw [ids,val];exact a.search
  refine ⟨ps,val.trans pts,len,by rw [patch_next,ids,a.start],mark_chain path ?_ bk⟩
  rw [ids]
  apply List.nodup_iff_injective_get.mpr
  intro i j eq
  have lt (k : Fin ads.length) : k.val < (model (vs.map Loc.point)).length := by
    simp [model,← a.len]
  exact Fin.ext (a.search.injective _ (lt i) _ (lt j) (by simpa [atAddr,List.get_eq_getElem] using eq))

end DCH.Unified.Merger.DisjointCoreWindow
