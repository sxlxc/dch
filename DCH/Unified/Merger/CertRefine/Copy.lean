module

public import DCH.Unified.Merger.CertRefine.CopyStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Copy
open PointerMachine HeapFrame DCH.Merger.Physical DCH.Unified.JoinDelete
open scoped Classical

structure Chunk (m : Mode) (frame : Rows 10) (s : Mem)
    (es : List Entry) (cells aux : Rows 10) (w : Word) : Prop where
  heap : s.heap = cells ∪ (aux ∪ frame)
  sep : cells.Disjoint (aux ∪ frame)
  apart : aux.Disjoint frame
  keys : cells.keys = (es.map Entry.addr).toFinset
  unique : (es.map Entry.addr).Nodup
  cacheKeys : ∀ tag, m = .vertex tag → aux.keys = (es.map Entry.cache).toFinset
  size : aux.keys.card = count m * es.length
  spine : Spine 1 cells w (es.map Entry.addr)
  rows : ∀ e ∈ es, (∃ next, cells.lookup e.addr = some (shell m e next)) ∧ hasCache m e aux

variable {m : Mode} {frame : Rows 10} {s t : Mem} {es : List Entry}
  {cells aux : Rows 10} {w : Word}

theorem Chunk.read (h : Chunk m frame s es cells aux w)
    {a : ℕ} {r : Row} (rd : frame.lookup a = some r) : s.heap.lookup a = some r := by
  have mem := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)
  rw [h.heap,Finmap.lookup_union_right (fun k => h.sep a k (Finmap.mem_union.mpr (.inr mem))),
    Finmap.lookup_union_right (fun k => h.apart a k mem),rd]

theorem Chunk.push (h : Chunk m frame s es cells aux (s.reg 1)) (e : Entry)
    (ht : t.heap = (extra m e s.heap).insert e.addr (shell m e (s.reg 1)))
    (fresh : e.addr ∉ extra m e s.heap)
    (cache : ∀ tag, m = .vertex tag → e.cache ∉ s.heap)
    (top : t.reg 1 = .ptr e.addr) :
    Chunk m frame t (e::es) (cells.insert e.addr (shell m e (s.reg 1)))
      (extra m e aux) (t.reg 1) := by
  have auxstep :
      extra m e s.heap = cells ∪ (extra m e aux ∪ frame) ∧
      cells.Disjoint (extra m e aux ∪ frame) ∧ (extra m e aux).Disjoint frame ∧
      (extra m e aux).keys.card = count m * (e::es).length ∧
      hasCache m e (extra m e aux) ∧
      ∀ x ∈ es, hasCache m x (extra m e aux) := by
    cases m with
    | report f => exact ⟨h.heap,h.sep,h.apart,by simpa [extra,count] using h.size,
        trivial,fun _ _ => trivial⟩
    | vertex tag =>
      have no := cache tag rfl
      rw [h.heap] at no
      simp only [Finmap.mem_union,not_or] at no
      have dis := rows_disjoint_union_right.mp h.sep
      have dc := rows_disjoint_comm (rows_disjoint_insert_left (rows_disjoint_comm dis.1)
        (row := pointRow e.src.point tag) no.1)
      refine ⟨?_,rows_disjoint_union_right.mpr ⟨dc,dis.2⟩,
        rows_disjoint_insert_left h.apart no.2.2,?_,Finmap.lookup_insert _,?_⟩
      · rw [h.heap,extra,rows_union_comm h.sep,rows_insert_union no.1,
          rows_insert_union no.2.2,extra,rows_union_comm (rows_disjoint_union_right.mpr ⟨dc,dis.2⟩)]
      · rw [extra,keys_insert_card_of_notMem _ (fun k => no.2.1 (Finmap.mem_keys.mp k)),
          h.size,List.length_cons,count,one_mul,one_mul]
      · intro x hx
        have old := (h.rows x hx).2
        simp only [hasCache,extra] at old ⊢
        have ne : x.cache ≠ e.cache := fun eq => no.2.1
          (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some old))
        rwa [Finmap.lookup_insert_of_ne _ ne]
  obtain ⟨he,dc,da,sz,here,there⟩ := auxstep
  rw [he] at fresh
  obtain ⟨nc,nf⟩ := not_or.mp (mt Finmap.mem_union.mpr fresh)
  have na : e.addr ∉ es.map Entry.addr := by
    rw [← List.mem_toFinset,← h.keys,Finmap.mem_keys]; exact nc
  refine ⟨by rw [ht,he,rows_insert_union nf],rows_disjoint_insert_left dc nf,da,
    by rw [keys_insert_eq,h.keys,List.map_cons,List.toFinset_cons],
    List.nodup_cons.mpr ⟨na,h.unique⟩,?_,sz,?_,?_⟩
  · intro tag eq; subst m; rw [extra,keys_insert_eq,h.cacheKeys tag rfl,List.map_cons,List.toFinset_cons]
  · refine ⟨top,_,Finmap.lookup_insert _,?_⟩
    have eq : shell m e (s.reg 1) 1 = s.reg 1 := by cases m <;> simp [shell,locatorRow,reportRow]
    rw [eq]
    exact h.spine.mono fun a ha => Finmap.lookup_insert_of_ne _ (fun eq => na (eq ▸ ha))
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨_,Finmap.lookup_insert _⟩,here⟩
    obtain ⟨⟨v,rd⟩,_⟩ := h.rows x hx
    have ne : x.addr ≠ e.addr := fun eq => na (eq ▸ List.mem_map_of_mem hx)
    exact ⟨⟨v,(Finmap.lookup_insert_of_ne _ ne).trans rd⟩,there _ hx⟩

def loop (m : Mode) : Program := repeatWhileNeq 0 8 8 ((step m).toRoutine 8)

theorem loop_runs (xs : List Cell) (src : Source frame m xs)
    (h : Chunk m frame s es cells aux (s.reg 1)) (cur : s.reg 0 = head xs)
    (nil : s.reg 8 = .nil) :
    ∃ t ys cs ps, (loop m).Runs s t (29 * xs.length + 1) (s.size + 2 * xs.length) ∧
      Chunk m frame t ys cs ps (t.reg 1) ∧
      ys.map Entry.src = xs.reverse ++ es.map Entry.src ∧
      ∀ i : Fin 16, 9 ≤ i.val → t.reg i = s.reg i := by
  induction xs generalizing s es cells aux with
  | nil => exact ⟨s,es,cells,aux,whileNeq_done (cur.trans nil.symm),h,rfl,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,rd,b,n⟩,need,tail⟩ := src
    have need' : Needs s.heap m c := by
      cases m with
      | report => trivial
      | vertex => obtain ⟨q,l,x,y⟩ := need; exact ⟨q,h.read l,x,y⟩
    obtain ⟨u,e,go,heap,srcEq,fresh,cache,next,top,keep⟩ :=
      step_runs s m c (head cs) cur r (h.read rd) b n need'
    have push := h.push e heap fresh cache top
    obtain ⟨v,ys,vs,ps,run,res,eq,pres⟩ :=
      ih tail push next ((keep 8 (by decide)).trans nil)
    have small : u.size ≤ s.size + 2 := by
      rw [Store.size,heap,keys_insert_eq]
      have bound := Finset.card_insert_le e.addr (extra m e s.heap).keys
      cases m with
      | report => exact bound.trans (Nat.le_succ _)
      | vertex =>
        simp only [extra,keys_insert_eq] at bound ⊢
        have := Finset.card_insert_le e.cache s.heap.keys
        unfold Store.size; omega
    have ne : s.reg 0 ≠ s.reg 8 := by rw [cur,nil,head]; simp
    refine ⟨v,ys,vs,ps,(whileNeq_step (g:=8) ne go run).mono
      (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),res,?_,
      fun i hi => (pres i hi).trans (keep i (by omega))⟩
    simp [eq,srcEq]

def init : Program := .seq 8 (rClear 8) (rClear 1)

def routine (m : Mode) : Program :=
  .seq 8 init (.seq 8 (loop m) (reverseSpine 1 1 0 2 8))

theorem runs (s : Mem) (m : Mode) (xs : List Cell) (src : Source s.heap m xs)
    (cur : s.reg 0 = head xs) :
    ∃ t es cells aux, (routine m).Runs s t (38 * xs.length + 12) (s.size + 2 * xs.length) ∧
      Chunk m s.heap t es cells aux (t.reg 0) ∧ es.map Entry.src = xs ∧
      ∀ i : Fin 16, 9 ≤ i.val → t.reg i = s.reg i := by
  let u := (s.put 8 .nil).put 1 .nil
  have ini : init.Runs s u 3 s.size := by
    exact (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono
      le_rfl (max_le le_rfl le_rfl)
  have empty : Chunk m s.heap u [] ∅ ∅ (u.reg 1) := by
    refine ⟨?_,fun _ k _ => Finmap.notMem_empty k,fun _ k _ => Finmap.notMem_empty k,
      by simp,by simp,by simp,by simp,?_,by simp⟩
    · change s.heap = ∅ ∪ (∅ ∪ s.heap); ext i; simp
    · change u.reg 1 = .nil; simp [u,Store.put]
  obtain ⟨v,ys,cs,ps,go,h,order,keep⟩ := loop_runs xs src empty
    (by simp [u,Store.put,cur]) (by simp [u,Store.put])
  simp only [List.map_nil,List.append_nil] at order
  have len : ys.length = xs.length := by simpa using congrArg List.length order
  obtain ⟨t,cs',rev,heap,dis,keys,spine,same,_,_,pres⟩ := reverseSpine_runs 1 1 0 2 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    h.heap h.sep h.keys h.unique h.spine
  have size : v.size ≤ s.size + 2 * xs.length := by
    rw [Store.size,h.heap,rows_union_card h.sep,rows_union_card h.apart,h.keys,
      List.toFinset_card_of_nodup h.unique,List.length_map,h.size,len]
    cases m <;> simp only [count,Store.size] <;> omega
  have su : u.size = s.size := rfl
  refine ⟨t,ys.reverse,cs',ps,(Routine.seq_runs 8 ini (Routine.seq_runs 8 go rev)).mono
    (by rw [List.length_map,len]; omega) (by omega),?_,
    by simp [List.map_reverse,order],?_⟩
  · refine ⟨heap,dis,h.apart,by simp [keys,h.keys,List.map_reverse],
      by simpa [List.map_reverse] using h.unique,?_,by simpa using h.size,
      by simpa [List.map_reverse] using spine,?_⟩
    · intro tag eq; simp [List.map_reverse,h.cacheKeys tag eq]
    intro e he
    obtain ⟨⟨w,l⟩,cache⟩ := h.rows e (List.mem_reverse.mp he)
    obtain ⟨r,rd,fields⟩ := same _ _ l
    refine ⟨⟨r 1,rd.trans (congrArg some ?_)⟩,cache⟩
    funext f
    by_cases eq : f = 1
    · subst f; cases m <;> simp [shell,reportRow,locatorRow]
    rw [fields _ eq]
    cases m <;> simp [shell,reportRow,locatorRow,Function.update_apply,eq]
  · intro i hi
    rw [pres i (by omega) (by omega) (by omega) (by omega),keep i hi]
    simp [u,Store.put,show i ≠ 1 by omega,show i ≠ 8 by omega]

end DCH.Unified.Merger.CertRefine.Copy
