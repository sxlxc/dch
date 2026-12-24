module
public import DCH.Unified.Merger.DisjointCoreFront.ClearOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open scoped Classical

variable {x : Data} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h f : Heap} {o : OwnerRec} {z : SiteData} {s : Store R_front 10}
  {a : Anchors} {root : Word}

theorem owner_ne_site (g : Graph x r h) (m : z ∈ x.both) (own : z.owner = some o) :
    o.addr ≠ z.addr := by
  obtain ⟨⟨p,q,lk⟩,rd,_⟩ := owner_access g m own
  intro eq
  rw [eq,lk] at rd
  have bad := congrFun (Option.some.inj rd) 6
  change Word.scalar _ = .nil at bad
  contradiction

def clearAndExtract : Routine R_front 10 :=
  .seq (Fin.castAdd spare (8 : Fin 35)) (clearOwner.bank spare) extractOwner

/-- The cleared graph is the exact intermediate state. The final heap
differs from it by the header update and one hardware release. -/
theorem clearAndExtract_runs (g : Graph x r h) (l : Logical x I H u)
    (part : Split s.heap h f) (m : z ∈ x.both) (own : z.owner = some o)
    (cur : (wide s).reg 0 = .ptr z.addr) (save : Saved a root (bank (wide s))) :
    ∃ t y w p q, clearAndExtract.Runs s t 33 s.size ∧
      Graph y r w ∧ Logical y I H u ∧ ClearedPair x y o ∧ y.lane = x.lane ∧
      y.archive = x.archive ∧ w.keys = h.keys ∧
      w.lookup z.addr = some (siteRow z p q) ∧
      Split t.heap ((w.insert z.addr (siteRow (unowned z) p q)).erase o.addr) f ∧
      t.heap.lookup o.addr = none ∧ Extracted a o (wide t) ∧
      Saved a root (bank (wide t)) ∧ (wide t).reg 0 = .ptr z.addr := by
  obtain ⟨v,w,i,j,first,pos,_,regs,sp,keys,graph,logic,clear⟩ :=
    clearOwner_runs (s:=wide s) g l part m own cur
  let ext := s.extra (R:=35) (K:=spare)
  have run := clearOwner.bank_runs ext first
  have eq : (wide s).extend ext = s := Store.extend_base _
  rw [eq] at run
  have red : wide (v.extend ext) = v := Store.base_extend ..
  obtain ⟨⟨p,q,lk⟩,rd,_⟩ := owner_access graph (z:=z) m own
  have kept : Saved a root (bank (wide (v.extend ext))) := by rw [red,regs];exact save
  have ptr : (wide (v.extend ext)).reg 0 = .ptr z.addr := by rw [red,pos,cur]
  have ne := owner_ne_site g m own
  obtain ⟨t,two,out,heap,back,site⟩ := extractOwner_runs kept ptr (sp.read lk) own (sp.read rd) ne
  have fresh := sp.sep _ (Finmap.mem_of_lookup_eq_some lk)
  have cut := (sp.insert fresh (siteRow (unowned z) p q)).erase
    (Finmap.mem_insert.mpr (Or.inr (Finmap.mem_of_lookup_eq_some rd)))
  refine ⟨_,_,_,p,q,(Routine.seq_runs _ run two).mono le_rfl (max_le le_rfl run.output_size),
    graph,logic,clear,rfl,rfl,keys,lk,?_,?_,out,back,site⟩
  · rw [heap];exact cut
  rw [heap,Finmap.lookup_erase]

/-- Owners already extracted from the working set exclude all residual
incoming pointers if their contacts cover the deleted node. -/
theorem no_incoming {y : Data} {removed : List OwnerRec} {b : Bool} {k : ℕ}
    (l : Logical x I H u) (sub : ∀ i d j, y.jump b i d = some j → x.jump b i d = some j)
    (done_ : ∀ o ∈ removed, ClearedPair x y o)
    (cover : ∀ o ∈ owners x, ∀ d, (x.lane b)[k]? = some (o.dst d) → o ∈ removed) :
    ∀ i d, y.jump b i d ≠ some k := by
  intro i d hit
  obtain ⟨z,m,o,n,_,_,_,_,dst⟩ := l.bypasses b i d k (sub i d k hit)
  exact (done_ o (cover _ (List.mem_filterMap.mpr ⟨z,m,n⟩) d dst) b i d k hit).2 dst

end DCH.Unified.Merger.DisjointCoreFront
