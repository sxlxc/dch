module

public import DCH.Unified.Merger.FingerTree24SplitJoin.LeafScratch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def placeItems : Code := Routine.seq gReg (stashLeaf.toRoutine gReg)
  (Routine.seq gReg (feedLoop false) (Routine.seq gReg (swapLeaf.toRoutine gReg)
    (Routine.seq gReg serveRight (freeLeaf.toRoutine gReg))))

def placeCost := stashLeaf.cost + swapLeaf.cost + freeLeaf.cost + 5*feedCost + 6

theorem rotateCell {p : ℕ} {row : Record} {a b f : Rows}
    (da : a.Disjoint (b ∪ (cell p row ∪ f))) (db : b.Disjoint (cell p row ∪ f))
    (n : p ∉ f) :
    a ∪ (b ∪ (cell p row ∪ f)) = cell p row ∪ (b ∪ (a ∪ f)) ∧
      p ∉ b ∪ (a ∪ f) ∧ b.Disjoint (a ∪ f) ∧ a.Disjoint f := by
  obtain ⟨e,d,af⟩ := swapFrame da db
  obtain ⟨e',d',af'⟩ := swapFrame af (cellDisj n)
  rw [e'] at d
  obtain ⟨e'',d'',bf⟩ := swapFrame d d'
  exact ⟨by rw [e,e',e''],d'' p (cell_mem.mpr rfl),bf,af'⟩

theorem placeItems_runs {a b f : Rows} {s : Mem} {row : Record}
    {l r : Wing} {v : NTree 0} {m : Item} {xs ys : List Item}
    (hh : s.heap = cell v.addr row ∪ (a ∪ (b ∪ f))) (n : v.addr ∉ a ∪ (b ∪ f))
    (da : a.Disjoint (b ∪ f)) (db : b.Disjoint f)
    (bl : Batch false m xs l a) (br : TailBatch m ys r b)
    (ord : loose l v r = xs ++ m :: ys) (io : AtLeaf l v r m s.base.reg)
    (sl : List.Pairwise (· < ·) ((l.body ++ xs).map Item.key))
    (sr : List.Pairwise (· < ·) ((m :: (ys ++ r.body)).map Item.key)) :
    ∃ t q k, placeItems.Runs s t k (f.keys.card + 2*((l.body ++ xs).length + (m :: (ys ++ r.body)).length) + 2) ∧
      Divided (l.body ++ xs) (m :: (ys ++ r.body)) q f t ∧ Preserved s t ∧
      k + C_pot_split * q ≤ C_pot_split * (credits l v r) + placeCost := by
  obtain ⟨u,h,init,hu,st,right,rep,last,hp,gl,ep,cur,stop⟩ := stashLeaf_exec hh io.root n
  have dn : v.addr ∉ f := fun hi => n (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hi))))
  obtain ⟨e,d,dh⟩ := swapFrame (cellDisj (row := h) n) da
  obtain ⟨e',d',_⟩ := swapFrame dh db
  rw [e,e'] at hu
  rw [e'] at d
  have first : s.reg (lo reg6) = endWord false (xs ++ m :: ys) := by rw [← ord]; exact io.first
  obtain ⟨w,x,p,k,left,hw,dx,ml,root,gm,cost⟩ :=
    serveLeft_runs bl hu d (gl.trans io.left) (ep.trans io.lep) (cur.trans first) (stop.trans io.pivot) sl
  obtain ⟨rot,n',db',dfx⟩ := rotateCell dx d' dn
  rw [rot] at hw
  obtain ⟨y,sw,hy,yp,gr,ey,iy,sy⟩ := swapLeaf_exec hw (root.trans hp) n'
  let h' := Function.update h 7 (w.reg accRoot)
  obtain ⟨j,dj,dh'⟩ := swapFrame (cellDisj (row := h') n') db'
  obtain ⟨j',dj',_⟩ := swapFrame dh' dfx
  rw [j,j'] at hy
  rw [j'] at dj
  have endp : s.reg (lo reg10) = endWord true (xs ++ m :: ys) := by rw [← ord]; exact io.last
  obtain ⟨z,o,q,k',run,hz,dz,mr,zp,work⟩ := serveRight_runs br hy dj
    (gr.trans (right.trans io.right)) (ey.trans (rep.trans io.rep))
    (iy.trans (last.trans endp)) (sy.trans gm) sr
  obtain ⟨rot',n'',df,fo⟩ := rotateCell dz dj' dn
  rw [rot'] at hz
  have st' : Stashed s h' := ⟨st.a,st.b,st.c,st.d⟩
  obtain ⟨t,free,ht,tl,tr,save⟩ := freeLeaf_exec hz (zp.trans yp) n'' st'
  have full := Routine.seq_runs gReg (stashLeaf.sound gReg init).1
    (Routine.seq_runs gReg left (Routine.seq_runs gReg (swapLeaf.sound gReg sw).1
      (Routine.seq_runs gReg run (freeLeaf.sound gReg free).1)))
  rw [← Finmap.union_assoc] at ht
  obtain ⟨xo,xf⟩ := (Finmap.disjoint_union_right ..).mp df
  refine ⟨t,p+q,_,full.mono le_rfl ?_,⟨x,o,p,q,ht,xo,
    (Finmap.disjoint_union_left ..).mpr ⟨xf,fo⟩,by rw [tl]; exact ml,by rw [tr]; exact mr,rfl⟩,save,?_⟩
  · have sa : s.size = 1 + (a.keys.card + (b.keys.card + f.keys.card)) := by
      rw [Store.size,hh,rows_union_card (cellDisj n),cellCard,rows_union_card da,rows_union_card db]
    have sz := left.output_size
    have so := run.output_size
    have ca := batchCard bl; have cb := tailCard br; have cx := ml.card_le
    have i : stashLeaf.allocs = 0 := rfl
    have j : swapLeaf.allocs = 0 := rfl
    have k : freeLeaf.allocs = 0 := rfl
    simp only [rows_union_card d',rows_union_card dj',rows_union_card (cellDisj dn),cellCard,
      List.length_append,List.length_cons,i,j,k] at sz so cx ⊢
    omega
  · have size := loose_len (l := l) (r := r) (v := v)
    rw [ord,List.length_append,List.length_cons] at size
    have le := Nat.mul_le_mul_left feedCost size
    unfold credits placeCost
    rw [Nat.mul_comm 5]
    simp only [Nat.mul_add] at le work ⊢
    omega
