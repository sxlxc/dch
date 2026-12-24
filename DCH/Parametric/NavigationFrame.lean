module

public import DCH.Parametric.NavigationRefresh
public import DCH.Machine.AllocationPhase
public import DCH.Machine.HeapFrameStep
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! Execute an allocating phase with a protected resident header at its
original address. A larger live address ensures both heaps choose the
same fresh names. The structural result therefore lives on the heap
with the base header removed and can survive attachment there. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationFrame
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

abbrev ident : Names := Function.Embedding.refl ℕ
private theorem sameRow {α} (r : α→Word) : HeapFrame.row ident r=r := by
  funext i;change HeapFrame.word ident (r i)=_;cases r i <;> rfl

private theorem trace {M : PointerMachine} (phase : ∀pc,AllocationPhase.allowed true (M.code pc))
    {s t : M.State} {k p} (run : Trace M s t k p) {frame h : Rows M.fields}
    (emb : Embeds ident frame s.heap h) (ceiling : frame.keys.sup Nat.succ≤s.heap.keys.sup Nat.succ) :
    ∃ u,Trace M (atHeap ident s h) (atHeap ident t u) k (p+frame.keys.card) ∧ Embeds ident frame t.heap u := by
  induction run generalizing h with
  | refl a =>
    exact ⟨h,by simpa only [atHeap,emb.card] using Trace.refl (atHeap ident a h),emb⟩
  | @step a b _ k p st _ ih =>
    have fits : Compatible ident a (atHeap ident a h) := by
      intro _ _ _
      change a.heap.keys.sup Nat.succ=h.keys.sup Nat.succ
      rw [emb.keys,Finset.sup_union]
      have same : a.heap.keys.image ident=a.heap.keys := by ext i;simp [ident]
      rw [same,max_eq_right ceiling]
    obtain ⟨m,one,after⟩ := HeapFrame.one st emb fits
    have grow : a.heap.keys⊆b.heap.keys := AllocationPhase.segment st (phase a.pc)
    have limit := ceiling.trans (Finset.sup_mono grow)
    obtain ⟨u,rest,done_⟩ := ih after limit
    have joined := Trace.step one rest
    have size : max h.keys.card (p+frame.keys.card)≤max a.heap.keys.card p+frame.keys.card := by rw [emb.card];omega
    exact ⟨u,joined.weaken le_rfl size,done_⟩
  | weaken _ kt pt ih =>
    obtain ⟨u,r,e⟩ := ih emb ceiling
    exact ⟨u,r.weaken kt (Nat.add_le_add_right pt _),e⟩

def excludeRow (s : PointerMachine.Store R F) (i : ℕ) : PointerMachine.Store R F := ⟨s.reg,s.heap.erase i⟩

/-- Transfer an actual run on the heap excluding one header to the full
heap, fixing every address and preserving that header verbatim. -/
theorem runs (P : Routine R F) (s : PointerMachine.Store R F) {a row k p t}
    (phase : ∀pc,AllocationPhase.allowed true (P.code pc))
    (header : s.heap.lookup a=some row) (high : ∃j∈s.heap.keys,a<j)
    (run : P.Runs (excludeRow s a) t k p) :
    ∃ u,P.Runs s u k (p+1) ∧ u.reg=t.reg ∧ u.heap.erase a=t.heap ∧ u.heap.lookup a=some row ∧ u.size=t.size+1 := by
  let frame : Rows F := Finmap.singleton a row
  have fc : frame.keys.card=1 := by simp [frame,Finmap.keys_singleton]
  have fk : frame.keys={a} := Finmap.keys_singleton ..
  have emb : Embeds ident frame (s.heap.erase a) s.heap := by
    constructor
    · ext i;by_cases eq : i=a
      · subst i;simp [fk,show a∈s.heap.keys from Finmap.mem_of_lookup_eq_some header]
      · simp [fk,Finmap.keys_erase,ident,eq]
    · intro i hit;change i∉frame.keys;rw [fk,Finset.mem_singleton]
      exact (Finset.mem_erase.mp (Finmap.keys_erase a s.heap ▸ hit)).1
    · intro i h rd
      have ne : i≠a := by intro eq;subst i;simp at rd
      rwa [sameRow,show ident i=i from rfl,← Finmap.lookup_erase_ne ne]
    · intro i h rd
      have eq : i=a := Finset.mem_singleton.mp (fk ▸ Finmap.mem_of_lookup_eq_some rd)
      subst i;have e : some row=some h := Finmap.lookup_singleton_eq.symm.trans rd
      exact header.trans e
  have cap : frame.keys.sup Nat.succ≤(s.heap.erase a).keys.sup Nat.succ := by
    obtain ⟨j,hit,lt⟩ := high
    have mem : j∈(s.heap.erase a).keys := by rw [Finmap.keys_erase];exact Finset.mem_erase.mpr ⟨lt.ne',hit⟩
    rw [fk,Finset.sup_singleton]
    exact (Nat.succ_le_succ lt.le).trans (Finset.le_sup (f:=Nat.succ) mem)
  obtain ⟨last,halt,walk⟩ := run
  obtain ⟨h,path,e⟩ := trace (M:=P.machine) phase walk emb cap
  change Embeds ident frame t.heap h at e
  let u : PointerMachine.Store R F := ⟨t.reg,h⟩
  have now : h.lookup a=some row := e.callerRow a row Finmap.lookup_singleton_eq
  have same : h.erase a=t.heap := by
    apply Finmap.ext_lookup;intro i
    by_cases eq : i=a
    · subst i;rw [Finmap.lookup_erase,eq_comm,Finmap.lookup_eq_none]
      intro hit
      exact e.separate _ (Finmap.mem_keys.mpr hit) (by simp [fk,ident])
    · rw [Finmap.lookup_erase_ne eq]
      cases rd : t.heap.lookup i with
      | some r =>
        have seen : h.lookup i=some (HeapFrame.row ident r) := e.localRow _ _ rd
        rwa [sameRow] at seen
      | none =>
        apply Finmap.lookup_eq_none.mpr;intro mem
        have inside := Finmap.mem_keys.mpr mem
        rw [e.keys,fk] at inside
        have local_ : i∈t.heap.keys := by simpa [ident,eq] using inside
        exact Finmap.lookup_eq_none.mp rd (Finmap.mem_keys.mp local_)
  have actual : P.Runs s u k (p+1) := by
    refine ⟨last,halt,?_⟩
    simpa only [atHeap,Routine.state,excludeRow,sameRow,fc,u] using path
  exact ⟨u,actual,rfl,same,now,by change h.keys.card=t.heap.keys.card+1;rw [e.card,fc]⟩

def hide (s : PointerMachine.Store R F) (xs : List ℕ) : PointerMachine.Store R F := ⟨s.reg,Arena.clearedRows s.heap xs⟩
def region (h : Rows F) (xs : List ℕ) : Rows F := Arena.clearedRows h (h.keys\xs.toFinset).toList

private theorem region_lookup (h : Rows F) (xs : List ℕ) (i : ℕ) :
    (region h xs).lookup i=if i∈xs then h.lookup i else none := by
  rw [region,Arena.clearedRows_lookup]
  by_cases hit : i∈xs <;> by_cases alive : i∈h.keys <;> simp_all [Finmap.mem_keys,Finmap.lookup_eq_none]

private theorem region_keys {h : Rows F} {xs : List ℕ} (live : xs.toFinset⊆h.keys) : (region h xs).keys=xs.toFinset := by
  ext i;simp only [Finmap.mem_keys,← Finmap.lookup_isSome,region_lookup,List.mem_toFinset]
  by_cases hi : i∈xs
  · simp [hi,Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (live (List.mem_toFinset.mpr hi)))]
  · simp [hi]

theorem runs_region (P : Routine R F) (s : PointerMachine.Store R F) (xs : List ℕ) {k p t}
    (phase : ∀pc,AllocationPhase.allowed true (P.code pc)) (live : xs.toFinset⊆s.heap.keys)
    (high : ∀i∈xs,∃j∈s.heap.keys,j∉xs ∧ i<j) (run : P.Runs (hide s xs) t k p) :
    ∃ u,P.Runs s u k (p+xs.toFinset.card) ∧ u.reg=t.reg ∧ Arena.clearedRows u.heap xs=t.heap ∧
      (∀i∈xs,u.heap.lookup i=s.heap.lookup i) ∧ u.size=t.size+xs.toFinset.card := by
  let frame := region s.heap xs
  have fk : frame.keys=xs.toFinset := region_keys live
  have ck (h : Rows F) (i : ℕ) : i∈(Arena.clearedRows h xs).keys ↔ i∈h.keys ∧ i∉xs := by
    simp only [Finmap.mem_keys,← Finmap.lookup_isSome,Arena.clearedRows_lookup]
    by_cases v : i∈xs <;> simp [v]
  have emb : Embeds ident frame (Arena.clearedRows s.heap xs) s.heap := by
    constructor
    · ext i
      simp only [Finset.mem_union,fk,List.mem_toFinset,Finset.mem_image,ident,Function.Embedding.refl_apply,exists_eq_right,ck]
      by_cases hi : i∈xs
      · exact iff_of_true (live (List.mem_toFinset.mpr hi)) (Or.inl hi)
      · simp [hi]
    · intro i hi;change i∉frame.keys;rw [fk,List.mem_toFinset];exact ((ck _ _).mp hi).2
    · intro i r rd;rw [Arena.clearedRows_lookup] at rd
      change s.heap.lookup i=some (HeapFrame.row ident r)
      rw [sameRow];split at rd <;> simp_all
    · intro i r rd;change (region s.heap xs).lookup i=some r at rd
      rw [region_lookup] at rd;split at rd <;> simp_all
  have cap : frame.keys.sup Nat.succ≤(Arena.clearedRows s.heap xs).keys.sup Nat.succ := by
    apply Finset.sup_le
    intro i hi; obtain ⟨j,alive,other,gt⟩ := high i (List.mem_toFinset.mp (fk ▸ hi))
    exact (Nat.succ_le_succ gt.le).trans (Finset.le_sup (f:=Nat.succ) ((ck _ _).mpr ⟨alive,other⟩))
  obtain ⟨last,halt,walk⟩ := run
  obtain ⟨h,path,e⟩ := trace (M:=P.machine) phase walk emb cap
  change Embeds ident frame t.heap h at e
  let u : PointerMachine.Store R F := ⟨t.reg,h⟩
  have restored : Arena.clearedRows h xs=t.heap := by
    apply Finmap.ext_lookup;intro i
    rw [Arena.clearedRows_lookup]
    by_cases hi : i∈xs
    · simp only [hi,↓reduceIte]
      symm;apply Finmap.lookup_eq_none.mpr
      intro inside;exact e.separate _ (Finmap.mem_keys.mpr inside) (fk ▸ List.mem_toFinset.mpr hi)
    · simp only [hi,↓reduceIte]
      cases rd : t.heap.lookup i with
      | some r => have seen : h.lookup i=some (HeapFrame.row ident r) := e.localRow _ _ rd
                  rwa [sameRow] at seen
      | none =>
        apply Finmap.lookup_eq_none.mpr;intro mem
        have inside := Finmap.mem_keys.mpr mem
        rw [e.keys,fk] at inside
        have local_ : i∈t.heap.keys := by simpa [ident,hi] using inside
        exact Finmap.lookup_eq_none.mp rd (Finmap.mem_keys.mp local_)
  have physical : P.Runs s u k (p+xs.toFinset.card) := by
    refine ⟨last,halt,?_⟩;simpa only [atHeap,Routine.state,hide,sameRow,fk,u] using path
  refine ⟨u,physical,rfl,restored,?_,by change h.keys.card=t.heap.keys.card+xs.toFinset.card;rw [e.card,fk]⟩
  intro i hit
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (live (List.mem_toFinset.mpr hit)))
  rw [rd];apply e.callerRow
  simpa only [frame,region_lookup,hit,↓reduceIte] using rd

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationFrame
