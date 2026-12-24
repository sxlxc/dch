module
public import DCH.Unified.Merger.SpineCore.CutLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

open DisjointCoreCreate.Bridge

variable {s : State} {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {v : Loc} {i a : Port}

def Pin (h : Heap) (v : Loc) (p : Word) :=
  ∃ row, h.lookup v.cache = some row ∧ row 8 = p

def Contacts (x : Data) (h : Heap) (v : Loc) (p : Word) :=
  (v.shortcut = none ∧ Pin h v p) ∨
  ∃ c ∈ x.cuts v.side, v.shortcut = some c.addr ∧
    ∃ l r u, Bracket (x.lane v.side) c l r ∧ Consecutive (x.lane v.side) l u ∧
      u.shortcut = some c.addr ∧ Pin h u p

def cutContact (a : Port) : Step 124 10 :=
  .seqList [.read a 8 a,.read a 6 a,.read a 1 a,.read a 2 a,.read a 8 a]

def probe (i a : Port) : Step 124 10 :=
  .seq (.read i 7 a) (.ifEq a 0 (.seq (.read i 2 a) (.read a 8 a)) (cutContact a))

theorem probe_exec (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (sp : Split s.heap h f) (nil : s.reg 0 = .nil) (mv : v ∈ x.all)
    (plain : ¬scalarTag h v.addr) (ptr : s.reg i = .ptr v.addr) (ia : i ≠ a) (na : (0 : Port) ≠ a) :
    ∃ p, (probe i a).exec s = some (s.put a p) ∧ Contacts x h v p := by
  obtain ⟨row,lk,cache,_,cut⟩ := (vertexAt live ov mv plain).loc
  cases eq : v.shortcut with
  | none =>
    obtain ⟨r,rd,_⟩ := ov.caches v mv
    refine ⟨r 8,?_,.inl ⟨eq,_,rd,rfl⟩⟩
    simp [probe,Step.exec,Store.put,ptr,sp.read lk,cut,eq,na,nil,ia,cache,sp.read rd,
      optPtr,Function.update_idem]
  | some j =>
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp (live.graph.shortcut v mv j eq)
    obtain ⟨l,r,br,t,rd,left,_⟩ := ov.endpoints _ _ m
    obtain ⟨_,ord,run⟩ := br.run.exists
    obtain ⟨u,pair,enter⟩ := Init.Ends.enter_of ord br.left br.neLeft run br.nonempty
    obtain ⟨z,zu,_⟩ := ov.caches _ (inAll br.left)
    have cacheLoc : z 6 = .ptr l.addr := by
      obtain ⟨q,hit,fields⟩ := ov.rows _ _ (live.placed.cache l (List.mem_toFinset.mpr (inAll br.left)))
      rw [Option.some.inj (zu.symm.trans hit)]
      exact (fields 6).resolve_right (by intro h; exact Word.noConfusion h.2.1)
    obtain ⟨pre,post,lane⟩ := pair
    have ml := inAll br.left
    obtain ⟨⟨_,ll,nextPtr⟩,_⟩ := DisjointCoreCreate.Back.link (live.graph.lanes v.side) ⟨pre,post,lane⟩
    have nextRow := sp.read (view_read live ov ml (live.placed.loc l (List.mem_toFinset.mpr ml) _ ll))
    have nxt : ∀ row, s.heap.lookup l.addr = some row → row 1 = .ptr u.addr := by
      intro z r; rw [Option.some.inj (r.symm.trans nextRow)]; exact nextPtr
    have mu : u ∈ x.all := inAll (b:=v.side) (by simp [lane])
    obtain ⟨_,ur,uc,_,_⟩ := (viewed live ov mu).1
    obtain ⟨w,rw',_⟩ := ov.caches _ mu
    refine ⟨w 8,?_,.inr ⟨c,m,eq,l,r,u,br,⟨pre,post,lane⟩,enter.2,_,rw',rfl⟩⟩
    simp [probe,cutContact,Step.seqList,Step.exec,Store.put,ptr,sp.read lk,cut,eq,na,nil,
      optPtr,sp.read rd,left,sp.read zu,cacheLoc,nextRow,nxt _ nextRow,sp.read ur,uc,sp.read rw',
      Function.update_idem]

end Extract

end DCH.Unified.Merger.SpineCore
