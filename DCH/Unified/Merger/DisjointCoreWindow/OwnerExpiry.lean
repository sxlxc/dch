module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {v : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {ps : MarkList}

theorem flag_iff :
    flag x a lo hi ps = true ↔
      ∃ i, word (choiceOf x a.pivot) = .ptr i ∧
        ∃ q ∈ ps.map Prod.snd, winnerWord x lo a.pivot hi q = .ptr i := by
  unfold flag winnerWord ownerWord
  cases choiceOf x a.pivot with
  | none => simp [centerSurvived,word,optPtr]
  | some pair =>
    obtain ⟨i,s⟩ := pair
    simp [centerSurvived,word,optPtr]
    exact ⟨fun ⟨i,q,m,e⟩ => ⟨q,⟨i,m⟩,e⟩,fun ⟨q,⟨i,m⟩,e⟩ => ⟨i,q,m,e⟩⟩

theorem marked_expiry
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip)
    (pts : ps.map Prod.snd = packet flip b xs) :
    ∀ᶠ τ in levels, removal x b a lo hi (flag x a lo hi ps) =
      expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  filter_upwards [splice_geometry out edit,allOwners out edit] with τ test owns
  obtain ⟨view,tst,fresh⟩ := test
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  apply tst.removal_eq live.graph
  rw [flag_iff,choice_word live.graph (inAll mp),pts]
  constructor
  · rintro ⟨i,eq,q,mq,hit⟩
    have owner : a.pivot.shortcut = some i := by
      cases e : a.pivot.shortcut <;> simp [e,optPtr] at eq ⊢
      exact eq
    have mem := live.graph.shortcut _ (inAll mp) _ owner
    rw [lane_side live.graph mp] at mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,ev,high⟩ := (owns q mq c mc).mp hit
    exact ⟨c,mc,owner,k,ev,_,fresh.symm ▸ List.mem_map_of_mem mq,high⟩
  rintro ⟨c,mc,link,k,ev,q,mq,hit⟩
  rw [fresh] at mq
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mq
  exact ⟨_,by rw [link];rfl,u,mu,(owns _ mu c mc).mpr ⟨k,ev,hit⟩⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
