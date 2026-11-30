import Mathlib

namespace Baker
variable {G : Type*} [AddCommGroup G]

/-- Partial sums of all the nonempty initial segments. -/
def walk : List G → List G
  | [] => []
  | x :: xs => x :: (walk xs).map (x + ·)

@[simp] private theorem walk_length (a : List G) : (walk a).length=a.length := by
  induction a with | nil => rfl | cons x a ih => simp [walk,ih]

private theorem walk_append (a b : List G) :
    walk (a++b)=walk a ++ (walk b).map (a.sum+·) := by
  induction a with
  | nil => simp [walk]
  | cons x a ih => simp [walk,ih,List.map_map,Function.comp_def,add_assoc]

private theorem shift_sum (a : G) (l : List G) :
    (l.map (a+·)).sum=l.length • a+l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,add_nsmul]; abel

private theorem end_mem (a : List G) (ha : a≠[]) : a.sum∈walk a := by
  induction a using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l x ih => simp [walk_append,walk]

variable [Fintype G]
noncomputable def All (l : List G) : Prop := l.Perm (Finset.univ : Finset G).toList
def Constructive (l : List G) : Prop := (0::walk l).Nodup

omit [AddCommGroup G] in
private theorem all_of_nodup {l : List G} (h : l.Nodup) (length : l.length=Fintype.card G) : All l := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq h (Finset.nodup_toList _)
  rw [Finset.toList_toFinset]
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup h,length]

private theorem end_two {l : List G} (h : All (0::l)) : l.sum+l.sum=0 := by
  classical
  have hs : l.sum=∑ x : G, x := by simpa [All] using h.sum_eq
  have hh := Equiv.sum_comp (Equiv.neg G) (fun x:G => x)
  change (∑ x : G, -x) = ∑ x : G,x at hh
  rw [Finset.sum_neg_distrib,←hs] at hh
  calc l.sum + l.sum = -l.sum + l.sum := by rw [hh]
       _ = 0 := neg_add_cancel _

omit [Fintype G] in
private theorem parity_multiple (h : G) (hh : h+h=0) (k : ℕ) :
    k • h=0 ∨ k • h=h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ih|ih <;> simp [succ_nsmul,ih,hh]

theorem no_cut (a b : List G) (ha : a≠[]) (hb : b≠[])
    (ordered : All (0::(a++b))) (original : Constructive (a++b)) :
    ¬Constructive (b++a) := by
  intro rotated
  have len := ordered.length_eq
  simp only [List.length_cons,List.length_append,Finset.length_toList,Finset.card_univ] at len
  have p := all_of_nodup original (by simpa using len)
  have q := all_of_nodup rotated (by simpa [Nat.add_comm] using len)
  have eq := (p.trans q.symm).sum_eq
  simp only [List.sum_cons,zero_add,walk_append,List.sum_append,shift_sum,walk_length] at eq
  have balance : b.length • a.sum = a.length • b.sum := by linear_combination (norm := abel) eq
  have ann : Fintype.card G • a.sum = 0 := card_nsmul_eq_zero
  rw [←len] at ann
  simp only [add_nsmul,one_nsmul,balance] at ann
  have one : a.sum+a.length • (a++b).sum=0 := by
    simp only [List.sum_append,nsmul_add]
    simpa only [add_comm,add_left_comm,add_assoc] using ann
  have hTwo := end_two ordered
  rcases parity_multiple _ hTwo a.length with h|h
  · rw [h,add_zero] at one
    apply (List.nodup_cons.mp original).1
    rw [walk_append]
    exact List.mem_append_left _ (one ▸ end_mem a ha)
  · have last : a.sum=(a++b).sum := by rw [h] at one; exact add_right_cancel (one.trans hTwo.symm)
    have ne := (List.nodup_cons.mp original).2
    rw [walk_append] at ne
    have dis := (List.nodup_append.mp ne).2.2
    apply dis _ (end_mem a ha) _ (List.mem_map.mpr ⟨b.sum,end_mem b hb,rfl⟩)
    simpa using last

/-- Baker's 2021 question. A genuine left shift of a sequencing never has distinct partial sums. -/
theorem no_nontrivial_shift (l : List G) (k : ℕ) (hn : l≠[]) (hk : k%l.length≠0)
    (ordered : All (0::l)) (original : Constructive l) : ¬Constructive (l.rotate k) := by
  let j := k%l.length
  have hl : 0<l.length := List.length_pos_iff.mpr hn
  have hj : j<l.length := Nat.mod_lt _ hl
  have A : l.take j ≠ [] := by intro e; have h:=congrArg List.length e; simp [Nat.min_eq_left hj.le] at h; exact hk h
  have B : l.drop j ≠ [] := by intro e; have h:=congrArg List.length e; simp at h; omega
  rw [←List.rotate_mod, List.rotate_eq_drop_append_take hj.le]
  apply no_cut _ _ A B
  · simpa only [List.take_append_drop] using ordered
  · simpa only [List.take_append_drop] using original

/-- The cyclic case, with the shift count understood modulo the number of nonzero entries. -/
theorem wcnt_021_10 (n : ℕ) [NeZero n] (l : List (ZMod n)) (k : ℕ)
    (ordered : All (0::l)) (original : Constructive l) (hk : k % (n-1) ≠ 0)
    (hn : 1 < n) : ¬Constructive (l.rotate k) := by
  have len := ordered.length_eq
  simp only [List.length_cons,Finset.length_toList,Finset.card_univ,ZMod.card] at len
  apply no_nontrivial_shift l k
  · intro h; simp [h] at len; omega
  · simpa [show n-1=l.length by omega] using hk
  · exact ordered
  · exact original

/-- Including the empty list, the only constructive rotations are the original ordering. -/
theorem constructive_rotate_iff (l : List G) (k : ℕ)
    (ordered : All (0::l)) (original : Constructive l) :
    Constructive (l.rotate k) ↔ l.rotate k = l := by
  constructor
  · intro h
    by_cases hl : l=[]
    · simp [hl]
    by_cases hz : k%l.length=0
    · rw [←List.rotate_mod, hz]; simp
    exact False.elim (no_nontrivial_shift l k hl hz ordered original h)
  · intro e
    rwa [e]

#print axioms constructive_rotate_iff
#print axioms wcnt_021_10
#print axioms no_nontrivial_shift
end Baker
